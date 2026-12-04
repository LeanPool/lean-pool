/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationCore

/-! # Generated one two three cross neighbor fourteen upgrades 09

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 10)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![3, 1, 2, 1], ![3, 0, 0, 3], ![5, -4, 1, 1],
          ![2, -3, 3, 1], ![4, 0, 0, 4], ![1, 0, 5, 1], ![6, -7, 0, 1], ![6, 2, 4, 2],
          ![2, -3, 5, 1], ![6, -5, 4, 1], ![3, -2, 6, 1], ![3, -3, 6, 1], ![6, 0, 0, 6],
          ![5, -4, 6, 1], ![8, -7, 4, 1], ![10, -8, 2, 2], ![6, -7, 5, 1], ![7, 0, 0, 7],
          ![7, -4, 7, 1], ![9, 3, 6, 3], ![4, -6, 6, 2], ![5, -9, 5, 1], ![3, -2, 9, 1],
          ![8, 0, 0, 8], ![8, 1, 9, 1], ![3, -4, 9, 1], ![6, -8, 7, 1], ![16, -7, 5, 1],
          ![2, 0, 10, 2], ![7, -9, 7, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![12, -14, 0, 2], ![11, -15, 0, 1], ![6, -5, 10, 1], ![3, -3, 11, 1],
          ![6, -3, 11, 1], ![12, 4, 8, 4], ![15, -12, 3, 3], ![6, -7, 10, 1],
          ![4, -6, 10, 2], ![3, -3, 12, 1], ![6, -6, 11, 1], ![3, -4, 12, 1],
          ![9, 5, 12, 1], ![12, -10, 8, 2], ![11, -6, 11, 1], ![11, 0, 0, 11],
          ![6, -4, 12, 2], ![6, -9, 9, 3], ![10, -10, 10, 1], ![5, -9, 11, 1],
          ![7, 1, 14, 1], ![6, -6, 12, 2], ![6, -8, 12, 1], ![8, -8, 12, 1],
          ![12, 0, 0, 12], ![14, -15, 7, 1], ![8, -9, 12, 1], ![8, -4, 14, 1],
          ![18, -7, 11, 1], ![10, -8, 12, 2], ![9, -10, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -12, 11, 1], ![16, -14, 8, 2], ![5, -7, 14, 1], ![13, 0, 0, 13], ![3, 0, 15, 3],
          ![2, 13, 15, 1], ![20, -16, 4, 4], ![13, -13, 11, 1], ![10, -15, 10, 1],
          ![12, -14, 10, 2], ![6, -7, 15, 1], ![18, -21, 0, 3], ![7, 1, 17, 1],
          ![11, -3, 16, 1], ![14, 0, 0, 14], ![6, -6, 16, 1], ![8, -14, 12, 1],
          ![14, -8, 14, 2], ![5, -7, 16, 1], ![8, -7, 16, 1], ![11, -16, 11, 1],
          ![9, -15, 12, 1], ![18, 6, 12, 6], ![11, -10, 15, 1], ![2, -3, 18, 1],
          ![8, -12, 12, 4], ![7, -3, 18, 1], ![10, -9, 16, 1], ![15, -10, 15, 1],
          ![6, -9, 15, 3], ![10, -18, 10, 2], ![8, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -12, 15, 1], ![6, -4, 18, 2], ![13, -23, 6, 1], ![0, 1, 20, 1],
          ![3, -4, 19, 1], ![11, -15, 14, 1], ![16, 0, 0, 16], ![9, -10, 17, 1],
          ![18, -15, 12, 3], ![16, 2, 18, 2], ![17, -3, 18, 1], ![8, -13, 16, 1],
          ![12, -8, 18, 1], ![10, -15, 15, 1], ![6, -8, 18, 2], ![9, -6, 18, 3],
          ![10, -17, 14, 1], ![12, -16, 14, 2], ![16, -15, 15, 1], ![17, 0, 0, 17],
          ![13, -7, 19, 1], ![21, 7, 14, 7], ![32, -14, 10, 2], ![13, -13, 17, 1],
          ![6, -7, 20, 1], ![4, 0, 20, 4], ![9, -9, 18, 3], ![10, -10, 19, 1],
          ![7, -8, 20, 1], ![13, -19, 14, 1], ![14, -18, 14, 2], ![9, -15, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -13, 18, 1], ![18, 0, 0, 18], ![14, -15, 17, 1], ![8, -12, 19, 1],
          ![6, -10, 20, 1], ![10, -19, 15, 1], ![24, -28, 0, 4], ![8, -8, 21, 1],
          ![11, -18, 16, 1], ![22, -30, 0, 2], ![13, -3, 22, 1], ![16, -18, 16, 1],
          ![15, -12, 18, 3], ![20, -19, 15, 1], ![12, -10, 20, 2], ![11, -12, 20, 1],
          ![19, 0, 0, 19], ![6, -6, 22, 2], ![18, -7, 21, 1], ![24, -21, 12, 3],
          ![11, -15, 19, 1], ![0, 5, 25, 1], ![12, -6, 22, 2], ![15, -15, 19, 1],
          ![8, -2, 24, 1], ![24, 8, 16, 8], ![0, 1, 25, 1], ![9, -10, 22, 1],
          ![12, -18, 18, 1], ![18, -19, 17, 1], ![30, -24, 6, 6], ![11, -13, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -20, 17, 1], ![12, -14, 20, 2], ![15, -15, 20, 1], ![16, -15, 20, 1],
          ![10, -14, 21, 1], ![18, -21, 15, 3], ![8, -12, 20, 4], ![5, -4, 25, 1],
          ![15, -14, 21, 1], ![6, -6, 24, 2], ![22, -23, 15, 1], ![12, -17, 20, 1],
          ![26, -12, 20, 1], ![12, -19, 19, 1], ![12, -12, 22, 2], ![8, -14, 22, 1],
          ![21, 0, 0, 21], ![6, -8, 24, 2], ![6, -7, 25, 1], ![18, -13, 22, 1],
          ![11, -20, 19, 1], ![9, -15, 22, 1], ![18, 10, 24, 2], ![21, -12, 21, 3],
          ![10, -19, 20, 1], ![24, -20, 16, 4], ![15, -19, 20, 1], ![6, -6, 26, 1],
          ![21, -16, 21, 1], ![16, -7, 25, 1], ![22, -12, 22, 2], ![6, -10, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -12, 24, 1], ![22, 0, 0, 22], ![27, 9, 18, 9], ![6, -8, 26, 1],
          ![8, -8, 26, 1], ![13, -7, 26, 1], ![12, -8, 24, 4], ![18, -12, 24, 1],
          ![8, -14, 24, 1], ![12, -18, 18, 6], ![25, -19, 20, 1], ![11, -12, 25, 1],
          ![12, -12, 25, 1], ![15, -27, 16, 1], ![20, -20, 20, 2], ![7, -13, 25, 1],
          ![12, -19, 22, 1], ![10, -18, 22, 2], ![15, -15, 24, 1], ![23, 0, 0, 23],
          ![15, -27, 15, 3], ![43, -23, 12, 1], ![14, 2, 28, 2], ![35, -28, 7, 7],
          ![10, -12, 26, 1], ![12, -12, 24, 4], ![12, 1, 29, 1], ![9, -6, 27, 3],
          ![11, -15, 25, 1], ![23, -19, 22, 1], ![12, -16, 24, 2], ![15, -15, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -10, 27, 1], ![16, -16, 24, 2], ![25, -7, 26, 1], ![10, -14, 26, 1],
          ![21, -28, 17, 1], ![18, -23, 21, 1], ![24, 0, 0, 24], ![15, -14, 26, 1],
          ![16, -25, 20, 1], ![28, -30, 14, 2], ![13, -19, 24, 1], ![15, -24, 21, 1],
          ![11, -13, 27, 1], ![24, 3, 27, 3], ![16, -18, 24, 2], ![20, -24, 21, 1],
          ![11, -16, 26, 1], ![16, -8, 28, 2], ![26, -23, 21, 1], ![13, -14, 27, 1],
          ![16, -16, 26, 1], ![21, -23, 22, 1], ![36, -14, 22, 2], ![9, -15, 27, 1],
          ![9, -12, 27, 3], ![20, -16, 24, 4], ![14, -15, 27, 1], ![12, -13, 28, 1],
          ![21, -16, 26, 1], ![21, -27, 20, 1], ![18, -20, 24, 2], ![18, -24, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -20, 25, 1], ![16, -24, 22, 2], ![30, -27, 19, 1], ![10, -12, 29, 1],
          ![18, -22, 24, 1], ![17, -7, 30, 1], ![32, -28, 16, 4], ![21, -20, 25, 1],
          ![10, -10, 30, 1], ![10, -14, 28, 2], ![48, -21, 15, 3], ![23, -22, 24, 1],
          ![11, -18, 27, 1], ![11, -3, 32, 1], ![26, 0, 0, 26], ![16, -18, 27, 1],
          ![12, -14, 29, 1], ![6, 0, 30, 6], ![14, -21, 21, 7], ![11, -12, 30, 1],
          ![13, -19, 27, 1], ![10, -15, 29, 1], ![4, 26, 30, 2], ![17, -19, 27, 1],
          ![20, -30, 20, 1], ![40, -32, 8, 8], ![16, -15, 29, 1], ![12, -20, 27, 1],
          ![21, -27, 21, 3], ![48, -23, 17, 1], ![26, -26, 22, 2], ![17, -18, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -24, 25, 1], ![20, -30, 20, 2], ![33, 11, 22, 11], ![27, 0, 0, 27],
          ![13, -17, 29, 1], ![13, -23, 26, 1], ![24, -28, 20, 4], ![9, -10, 32, 1],
          ![18, -23, 26, 1], ![12, -14, 30, 2], ![22, -35, 17, 1], ![25, -22, 26, 1],
          ![14, -10, 32, 1], ![15, -27, 24, 1], ![36, -42, 0, 6], ![21, -31, 21, 1],
          ![20, -27, 24, 1], ![14, 2, 34, 2], ![12, -19, 29, 1], ![12, -17, 30, 1],
          ![13, -23, 27, 1], ![33, -45, 0, 3], ![22, -6, 32, 2], ![21, -13, 31, 1],
          ![8, -13, 32, 1], ![28, 0, 0, 28], ![32, -19, 27, 1], ![15, -20, 29, 1],
          ![11, -16, 31, 1], ![22, -19, 29, 1], ![12, -12, 32, 2], ![18, -24, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -15, 30, 3], ![16, -28, 24, 2], ![15, -7, 34, 1], ![12, -23, 28, 1],
          ![13, -17, 31, 1], ![9, -15, 32, 1], ![28, -16, 28, 4], ![9, -9, 33, 3],
          ![14, -15, 32, 1], ![10, -14, 32, 2], ![15, -27, 26, 1], ![13, -18, 31, 1],
          ![16, -20, 30, 1], ![21, -35, 20, 1], ![16, -14, 32, 2], ![15, -29, 25, 1],
          ![29, 0, 0, 29], ![22, -32, 22, 2], ![18, -9, 33, 3], ![12, -8, 35, 1],
          ![15, -19, 31, 1], ![27, -23, 28, 1], ![18, -30, 24, 2], ![13, -12, 34, 1],
          ![30, -20, 29, 1], ![36, 12, 24, 12], ![20, -19, 31, 1], ![11, -18, 32, 1],
          ![13, -24, 29, 1], ![6, -3, 37, 1], ![22, -20, 30, 2], ![41, -31, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -29, 26, 1], ![4, -6, 36, 2], ![13, -7, 36, 1], ![12, -23, 30, 1],
          ![45, -36, 9, 9], ![17, -23, 30, 1], ![16, -24, 24, 8], ![11, -12, 35, 1],
          ![10, -15, 34, 1], ![14, -6, 36, 2], ![38, -23, 27, 1], ![18, -21, 30, 3],
          ![14, -20, 32, 1], ![27, -35, 22, 1], ![20, -18, 32, 2], ![17, -32, 25, 1],
          ![30, -29, 26, 1], ![30, -20, 30, 2], ![30, -19, 31, 1], ![10, -14, 35, 1],
          ![7, 0, 35, 7], ![16, -23, 31, 1], ![12, -18, 30, 6], ![15, -14, 35, 1],
          ![8, -12, 36, 1], ![20, -36, 20, 4], ![10, -15, 35, 1], ![13, -12, 36, 1],
          ![32, -22, 30, 1], ![9, -9, 36, 3], ![16, -28, 28, 2], ![23, -27, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![24, -24, 30, 2], ![38, -47, 9, 1], ![26, -25, 30, 1],
          ![14, -10, 37, 1], ![13, -23, 32, 1], ![12, -8, 36, 4], ![21, -15, 35, 1],
          ![18, -18, 33, 3], ![26, -46, 12, 2], ![17, -27, 30, 1], ![18, -19, 34, 1],
          ![27, -13, 35, 1], ![21, -27, 30, 1], ![0, 2, 40, 2], ![9, -12, 36, 3],
          ![15, -20, 34, 1], ![6, -8, 38, 2], ![20, -35, 25, 1], ![28, -33, 26, 1],
          ![11, -16, 36, 1], ![39, 13, 26, 13], ![22, -30, 28, 2], ![21, -20, 34, 1],
          ![14, -25, 32, 1], ![32, 0, 0, 32], ![27, 15, 36, 3], ![42, -49, 0, 7],
          ![23, -33, 27, 1], ![20, -27, 31, 1], ![18, -20, 34, 2], ![9, -15, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -22, 34, 1], ![36, -30, 24, 6], ![14, -15, 37, 1], ![11, -18, 36, 1],
          ![13, -18, 36, 1], ![33, -39, 22, 1], ![32, 4, 36, 4], ![11, -10, 39, 1],
          ![21, -28, 31, 1], ![34, -6, 36, 2], ![28, -27, 31, 1], ![10, -19, 36, 1],
          ![33, -18, 33, 3], ![15, -19, 36, 1], ![16, -26, 32, 2], ![15, -29, 31, 1],
          ![25, -30, 30, 1], ![24, -16, 36, 2], ![22, -35, 27, 1], ![33, 0, 0, 33],
          ![16, -22, 35, 1], ![23, -39, 24, 1], ![20, -30, 30, 2], ![13, -18, 37, 1],
          ![28, -17, 36, 1], ![12, -16, 36, 4], ![43, -19, 32, 1], ![22, -22, 35, 1],
          ![18, -18, 37, 1], ![25, -19, 36, 1], ![18, -12, 36, 6], ![13, -19, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 34, 1], ![20, -34, 28, 2], ![33, -39, 24, 1], ![26, -22, 35, 1],
          ![33, -32, 29, 1], ![18, -27, 27, 9], ![24, -32, 28, 4], ![12, -20, 37, 1],
          ![14, -20, 37, 1], ![32, -30, 30, 2], ![22, -19, 37, 1], ![20, -22, 36, 1],
          ![17, -30, 32, 1], ![26, -31, 31, 1], ![34, 0, 0, 34], ![15, -25, 35, 1],
          ![30, -30, 30, 3], ![26, -14, 38, 2], ![20, -35, 29, 1], ![20, -27, 34, 1],
          ![21, -25, 35, 1], ![21, -23, 36, 1], ![42, 14, 28, 14], ![15, -27, 33, 3],
          ![15, -14, 40, 1], ![64, -28, 20, 4], ![25, -27, 34, 1], ![10, -15, 40, 1],
          ![13, -8, 42, 1], ![30, -35, 29, 1], ![26, -26, 34, 2], ![23, -33, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -15, 40, 1], ![12, -14, 40, 2], ![21, 3, 42, 3], ![20, -35, 30, 1],
          ![17, -27, 35, 1], ![18, -23, 37, 1], ![8, 0, 40, 8], ![13, -19, 39, 1],
          ![26, -35, 30, 1], ![18, -18, 36, 6], ![28, -7, 41, 1], ![12, -17, 40, 1],
          ![13, -24, 37, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Witnesses :
    Fin 16 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block015Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153_checked :
    ∀ b : Fin 16,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Block015_checked

/-- The checked finite certificate for representative 153. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative153_checked

/-- Escalation code for representative 154. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 11)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 154. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![1, -1, 2, 1], ![3, 0, 0, 3], ![4, -3, 2, 1],
          ![7, -4, 1, 1], ![4, 0, 0, 4], ![0, 1, 5, 1], ![4, -3, 4, 1], ![2, -2, 4, 2],
          ![6, 0, 5, 1], ![6, 3, 5, 1], ![4, -1, 6, 1], ![7, -7, 3, 1], ![6, 0, 0, 6],
          ![3, -4, 6, 1], ![12, -9, -4, 1], ![8, -6, 4, 2], ![5, -3, 7, 1], ![7, 0, 0, 7],
          ![2, -2, 8, 1], ![3, -3, 6, 3], ![14, -8, 2, 2], ![3, -4, 8, 1], ![4, -1, 9, 1],
          ![8, 0, 0, 8], ![11, -5, 7, 1], ![8, -5, 8, 1], ![6, -6, 8, 1],
          ![11, -10, 5, 1], ![0, 2, 10, 2], ![2, -3, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 154. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![8, -6, 8, 2], ![8, -6, 9, 1], ![12, -7, 8, 1], ![6, -5, 10, 1],
          ![11, -10, 7, 1], ![4, -4, 8, 4], ![12, -9, 6, 3], ![8, -10, 8, 1],
          ![12, 0, 10, 2], ![7, -13, 6, 1], ![6, -11, 8, 1], ![7, -8, 10, 1],
          ![8, -10, 9, 1], ![12, 6, 10, 2], ![7, -12, 8, 1], ![11, 0, 0, 11],
          ![8, -2, 12, 2], ![21, -12, 3, 3], ![10, -5, 12, 1], ![10, -10, 10, 1],
          ![7, -9, 11, 1], ![14, -14, 6, 2], ![18, -14, 6, 1], ![5, -8, 12, 1],
          ![12, 0, 0, 12], ![13, -9, 11, 1], ![5, -4, 14, 1], ![6, -7, 13, 1],
          ![3, -5, 14, 1], ![6, -8, 12, 2], ![6, -10, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 154. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![4, -6, 14, 1], ![24, -18, -8, 2], ![7, -3, 15, 1], ![13, 0, 0, 13], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 154. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Block002_checked

/-- The checked finite certificate for representative 154. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative154_checked

/-- Escalation code for representative 155. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 12)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 155. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![2, 3, 1, 1], ![3, 0, 0, 3], ![7, -2, 1, 1],
          ![1, 1, 4, 1], ![4, 0, 0, 4], ![4, -4, 3, 1], ![2, -3, 4, 1], ![4, 6, 2, 2],
          ![7, -3, 4, 1], ![4, -5, 4, 1], ![4, 0, 6, 1], ![2, 7, 5, 1], ![6, 0, 0, 6],
          ![5, -8, 3, 1], ![5, 1, 7, 1], ![14, -4, 2, 2], ![1, 1, 8, 1], ![7, 0, 0, 7],
          ![5, -4, 7, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 155. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Block000_checked

/-- The checked finite certificate for representative 155. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative155_checked

/-- Escalation code for representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 13)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![6, -2, -1, 1], ![3, 0, 0, 3], ![2, -3, 2, 1],
          ![3, -5, 1, 1], ![4, 0, 0, 4], ![2, -2, 4, 1], ![0, 1, 5, 1], ![12, -4, -2, 2],
          ![2, -2, 5, 1], ![2, -3, 5, 1], ![3, 0, 6, 1], ![5, -4, 5, 1], ![6, 0, 0, 6],
          ![6, -5, 5, 1], ![2, -1, 7, 1], ![4, -6, 4, 2], ![3, -5, 6, 1], ![7, 0, 0, 7],
          ![8, -5, 6, 1], ![18, -6, -3, 3], ![6, -10, 2, 2], ![2, 3, 9, 1],
          ![6, -3, 8, 1], ![8, 0, 0, 8], ![2, -2, 9, 1], ![6, -5, 8, 1], ![8, -7, 7, 1],
          ![10, -10, 5, 1], ![4, -4, 8, 2], ![2, -2, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![0, 2, 10, 2], ![5, -6, 9, 1], ![5, -4, 10, 1], ![13, -10, 6, 1],
          ![5, -5, 10, 1], ![24, -8, -4, 4], ![6, -9, 6, 3], ![13, -8, 8, 1],
          ![4, -4, 10, 2], ![11, -5, 10, 1], ![3, -2, 12, 1], ![5, -2, 12, 1],
          ![9, -11, 8, 1], ![4, -6, 10, 2], ![12, -7, 10, 1], ![11, 0, 0, 11],
          ![6, 0, 12, 2], ![9, -15, 3, 3], ![10, -11, 9, 1], ![6, -10, 10, 1],
          ![9, -1, 13, 1], ![10, -8, 10, 2], ![10, -6, 12, 1], ![8, -7, 12, 1],
          ![12, 0, 0, 12], ![7, -1, 14, 1], ![7, -2, 14, 1], ![7, -12, 10, 1],
          ![9, -6, 13, 1], ![12, -10, 10, 2], ![6, 5, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -2, 14, 1], ![4, -2, 14, 2], ![8, -8, 13, 1], ![13, 0, 0, 13], ![6, -6, 12, 3],
          ![7, -11, 12, 1], ![8, -12, 8, 4], ![21, -10, 10, 1], ![6, -5, 15, 1],
          ![6, -10, 12, 2], ![10, -10, 13, 1], ![0, 3, 15, 3], ![11, -8, 14, 1],
          ![9, -11, 13, 1], ![14, 0, 0, 14], ![15, -12, 12, 1], ![12, -13, 12, 1],
          ![16, -10, 12, 2], ![5, -2, 17, 1], ![2, -3, 17, 1], ![18, -12, 12, 1],
          ![12, -8, 15, 1], ![36, -12, -6, 6], ![12, -11, 14, 1], ![8, -15, 12, 1],
          ![12, -20, 4, 4], ![10, -10, 15, 1], ![12, -12, 14, 1], ![16, -13, 13, 1],
          ![6, -6, 15, 3], ![4, 6, 18, 2], ![8, -3, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -15, 13, 1], ![12, -6, 16, 2], ![5, -5, 18, 1], ![10, -17, 12, 1],
          ![16, -13, 14, 1], ![9, -16, 13, 1], ![16, 0, 0, 16], ![9, -6, 18, 1],
          ![6, -9, 15, 3], ![4, -4, 18, 2], ![17, -12, 15, 1], ![20, -15, 13, 1],
          ![6, -8, 18, 1], ![15, -5, 18, 1], ![12, -10, 16, 2], ![9, 0, 18, 3],
          ![10, -11, 17, 1], ![16, -14, 14, 2], ![13, -18, 13, 1], ![17, 0, 0, 17],
          ![6, -10, 18, 1], ![42, -14, -7, 7], ![20, -20, 10, 2], ![16, -17, 14, 1],
          ![20, -16, 14, 1], ![8, -8, 16, 4], ![15, -12, 15, 3], ![15, -10, 18, 1],
          ![20, -15, 15, 1], ![7, -7, 20, 1], ![4, -4, 20, 2], ![18, -18, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -17, 15, 1], ![18, 0, 0, 18], ![20, -12, 17, 1], ![8, -15, 17, 1],
          ![10, -11, 19, 1], ![13, -15, 17, 1], ![0, 4, 20, 4], ![18, -22, 12, 1],
          ![16, -7, 20, 1], ![10, -12, 18, 2], ![12, -16, 17, 1], ![11, -10, 20, 1],
          ![18, -15, 15, 3], ![17, -23, 12, 1], ![10, -8, 20, 2], ![10, -17, 17, 1],
          ![19, 0, 0, 19], ![26, -20, 12, 2], ![15, -17, 17, 1], ![6, -3, 21, 3],
          ![11, -12, 20, 1], ![23, -15, 17, 1], ![10, -10, 20, 2], ![7, -8, 22, 1],
          ![6, -5, 23, 1], ![48, -16, -8, 8], ![17, -18, 17, 1], ![12, -8, 22, 1],
          ![19, -16, 18, 1], ![9, -6, 23, 1], ![12, -18, 12, 6], ![18, -23, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -18, 18, 1], ![26, -16, 16, 2], ![13, -6, 23, 1], ![10, -15, 20, 1],
          ![13, -10, 22, 1], ![9, -15, 18, 3], ![8, -8, 20, 4], ![12, -11, 22, 1],
          ![16, -17, 19, 1], ![22, -10, 20, 2], ![21, -32, 5, 1], ![6, -7, 24, 1],
          ![18, -10, 22, 1], ![10, -10, 23, 1], ![6, -4, 24, 2], ![6, -8, 24, 1],
          ![21, 0, 0, 21], ![10, -4, 24, 2], ![13, -22, 17, 1], ![16, -17, 20, 1],
          ![18, -12, 22, 1], ![13, -21, 18, 1], ![18, -22, 16, 2], ![24, -15, 18, 3],
          ![6, -7, 25, 1], ![8, -12, 20, 4], ![19, -21, 18, 1], ![8, -13, 23, 1],
          ![18, -11, 23, 1], ![7, -11, 24, 1], ![24, -14, 20, 2], ![8, -5, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -21, 19, 1], ![22, 0, 0, 22], ![54, -18, -9, 9], ![16, -7, 25, 1],
          ![11, -20, 20, 1], ![6, -10, 25, 1], ![12, 0, 24, 4], ![10, -17, 22, 1],
          ![8, -13, 24, 1], ![18, -30, 6, 6], ![15, -17, 22, 1], ![20, -20, 20, 1],
          ![16, -15, 23, 1], ![9, -16, 23, 1], ![20, -22, 18, 2], ![22, -16, 22, 1],
          ![8, -1, 28, 1], ![12, -20, 20, 2], ![12, -12, 25, 1], ![23, 0, 0, 23],
          ![6, 9, 27, 3], ![7, -13, 25, 1], ![18, -2, 26, 2], ![14, -21, 14, 7],
          ![26, -13, 23, 1], ![20, -16, 20, 4], ![21, -25, 18, 1], ![18, -9, 24, 3],
          ![22, -22, 20, 1], ![17, -23, 20, 1], ![20, -12, 24, 2], ![18, -26, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -16, 24, 1], ![16, -14, 24, 2], ![11, -15, 25, 1], ![22, -23, 20, 1],
          ![12, -21, 22, 1], ![15, -21, 22, 1], ![24, 0, 0, 24], ![10, -11, 27, 1],
          ![11, -18, 24, 1], ![14, -2, 28, 2], ![17, -26, 19, 1], ![16, -18, 24, 1],
          ![13, -22, 22, 1], ![6, -6, 27, 3], ![14, -4, 28, 2], ![8, -15, 26, 1],
          ![6, -7, 29, 1], ![14, -24, 20, 2], ![21, -20, 23, 1], ![12, -13, 27, 1],
          ![12, -23, 22, 1], ![9, -11, 28, 1], ![18, -12, 26, 2], ![18, -15, 26, 1],
          ![18, -15, 24, 3], ![24, -20, 20, 4], ![17, -18, 25, 1], ![16, -7, 29, 1],
          ![22, -23, 22, 1], ![17, -7, 29, 1], ![12, 10, 30, 2], ![24, -21, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -13, 28, 1], ![22, -4, 28, 2], ![22, -18, 25, 1], ![22, -27, 20, 1],
          ![18, -23, 23, 1], ![12, -16, 27, 1], ![8, -4, 28, 4], ![18, -25, 22, 1],
          ![16, -22, 24, 1], ![16, -16, 26, 2], ![30, -30, 15, 3], ![10, -17, 27, 1],
          ![22, -28, 20, 1], ![11, -15, 28, 1], ![26, 0, 0, 26], ![8, -13, 29, 1],
          ![16, -23, 24, 1], ![12, -12, 24, 6], ![21, -35, 7, 7], ![9, -16, 28, 1],
          ![22, -26, 22, 1], ![21, -23, 24, 1], ![14, -22, 24, 2], ![18, -20, 26, 1],
          ![20, -15, 28, 1], ![16, -24, 16, 8], ![21, -15, 28, 1], ![12, -12, 30, 1],
          ![6, -6, 30, 3], ![18, -26, 23, 1], ![42, -20, 20, 2], ![23, -20, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -12, 30, 1], ![12, -10, 30, 2], ![66, -22, -11, 11], ![27, 0, 0, 27],
          ![7, -8, 32, 1], ![26, -22, 25, 1], ![12, -20, 24, 4], ![18, -18, 28, 1],
          ![12, -8, 32, 1], ![20, -20, 26, 2], ![11, -17, 29, 1], ![28, -20, 26, 1],
          ![10, -15, 30, 1], ![20, -16, 29, 1], ![0, 6, 30, 6], ![16, -25, 25, 1],
          ![20, -21, 27, 1], ![22, -16, 28, 2], ![13, -22, 27, 1], ![16, -20, 28, 1],
          ![25, -26, 24, 1], ![15, -18, 27, 3], ![18, -22, 26, 2], ![20, -15, 30, 1],
          ![20, -20, 28, 1], ![28, 0, 0, 28], ![11, -17, 30, 1], ![33, -20, 26, 1],
          ![8, -15, 31, 1], ![13, -25, 26, 1], ![30, -24, 24, 2], ![18, -25, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -12, 30, 3], ![24, -26, 24, 2], ![17, -27, 25, 1], ![20, -11, 32, 1],
          ![18, -15, 31, 1], ![9, -11, 33, 1], ![32, -20, 24, 4], ![39, -30, 18, 3],
          ![20, -12, 32, 1], ![10, -4, 34, 2], ![13, -23, 28, 1], ![16, -23, 28, 1],
          ![16, -7, 34, 1], ![30, -22, 27, 1], ![4, -6, 34, 2], ![20, -21, 29, 1],
          ![29, 0, 0, 29], ![36, -24, 24, 2], ![15, -15, 30, 3], ![16, -20, 30, 1],
          ![10, -16, 32, 1], ![15, -29, 25, 1], ![24, -16, 30, 2], ![15, -16, 32, 1],
          ![20, -20, 30, 1], ![72, -24, -12, 12], ![13, -23, 29, 1], ![10, -17, 32, 1],
          ![7, -12, 34, 1], ![25, -29, 25, 1], ![24, -22, 28, 2], ![26, -38, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 28, 1], ![16, -30, 24, 2], ![13, -20, 31, 1], ![12, -18, 32, 1],
          ![18, -27, 18, 9], ![9, -16, 33, 1], ![24, -40, 8, 8], ![18, -26, 28, 1],
          ![19, -26, 28, 1], ![20, -20, 30, 2], ![17, -28, 27, 1], ![39, -24, 24, 3],
          ![18, -13, 34, 1], ![3, -5, 37, 1], ![24, -24, 28, 2], ![18, -30, 26, 1],
          ![32, -31, 24, 1], ![32, -26, 26, 2], ![21, -13, 34, 1], ![13, -20, 32, 1],
          ![14, -14, 28, 7], ![13, -18, 33, 1], ![12, -12, 30, 6], ![10, -16, 34, 1],
          ![12, -16, 34, 1], ![8, 12, 36, 4], ![18, -18, 33, 1], ![12, -21, 32, 1],
          ![30, -40, 18, 1], ![33, -15, 30, 3], ![16, -6, 36, 2], ![12, -17, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![20, -30, 26, 2], ![21, -25, 30, 1], ![32, -22, 30, 1],
          ![13, -22, 32, 1], ![23, -37, 22, 1], ![24, -12, 32, 4], ![13, -18, 34, 1],
          ![9, -6, 36, 3], ![10, -10, 36, 2], ![16, -28, 29, 1], ![26, -27, 29, 1],
          ![18, -18, 34, 1], ![13, -21, 33, 1], ![20, -34, 24, 2], ![15, -6, 36, 3],
          ![18, -25, 31, 1], ![32, -26, 28, 2], ![19, -21, 33, 1], ![1, 0, 40, 1],
          ![30, -25, 30, 1], ![78, -26, -13, 13], ![18, -32, 26, 2], ![26, -30, 28, 1],
          ![20, -35, 25, 1], ![32, 0, 0, 32], ![27, -33, 24, 3], ![0, 7, 35, 7],
          ![12, -13, 37, 1], ![17, -18, 35, 1], ![18, -12, 36, 2], ![12, -21, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -23, 33, 1], ![12, -18, 30, 6], ![17, -21, 34, 1], ![16, -10, 38, 1],
          ![28, -21, 33, 1], ![15, -29, 30, 1], ![8, -8, 36, 4], ![20, -29, 30, 1],
          ![12, -22, 34, 1], ![34, -24, 30, 2], ![17, -31, 29, 1], ![20, -31, 29, 1],
          ![36, -21, 30, 3], ![25, -29, 30, 1], ![40, -30, 26, 2], ![22, -26, 32, 1],
          ![16, -30, 30, 1], ![12, -16, 36, 2], ![15, -25, 33, 1], ![33, 0, 0, 33],
          ![18, -23, 34, 1], ![17, -32, 29, 1], ![30, -10, 36, 2], ![10, -17, 37, 1],
          ![27, -26, 32, 1], ![24, -20, 32, 4], ![15, -17, 37, 1], ![27, -22, 34, 1],
          ![10, -15, 38, 1], ![18, -26, 33, 1], ![18, 0, 36, 6], ![26, -25, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -31, 28, 1], ![20, -22, 34, 2], ![18, -30, 31, 1], ![9, -16, 38, 1],
          ![12, -23, 35, 1], ![27, -45, 9, 9], ![32, -28, 28, 4], ![26, -33, 29, 1],
          ![21, -32, 30, 1], ![26, -36, 26, 2], ![37, -37, 25, 1], ![18, -13, 39, 1],
          ![22, -23, 35, 1], ![37, -31, 29, 1], ![34, 0, 0, 34], ![17, -26, 34, 1],
          ![30, -33, 27, 3], ![12, -20, 36, 2], ![20, -24, 35, 1], ![11, -18, 38, 1],
          ![18, -30, 32, 1], ![31, -35, 28, 1], ![84, -28, -14, 14], ![18, -30, 30, 3],
          ![16, -25, 35, 1], ![40, -40, 20, 4], ![15, -21, 37, 1], ![20, -25, 35, 1],
          ![8, -7, 42, 1], ![17, -16, 39, 1], ![32, -34, 28, 2], ![20, -21, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -17, 39, 1], ![40, -32, 28, 2], ![27, -3, 39, 3], ![16, -28, 34, 1],
          ![11, -20, 38, 1], ![18, -22, 37, 1], ![16, -16, 32, 8], ![23, -40, 26, 1],
          ![22, -13, 40, 1], ![30, -24, 30, 6], ![38, -30, 31, 1], ![12, -23, 37, 1],
          ![16, -27, 35, 1], ![13, -21, 38, 1], ![30, -20, 36, 2], ![26, -35, 30, 1],
          ![25, -32, 32, 1], ![40, -30, 30, 2], ![19, -31, 33, 1], ![22, -23, 37, 1],
          ![30, -18, 36, 3], ![23, -31, 33, 1], ![14, -14, 40, 2], ![26, -27, 35, 1],
          ![22, -33, 32, 1], ![8, -8, 40, 4], ![33, -43, 24, 1], ![24, -21, 36, 3],
          ![18, -35, 31, 1], ![14, -14, 35, 7], ![36, -36, 28, 2], ![15, -12, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -32, 32, 1], ![32, -34, 30, 2], ![6, -10, 43, 1], ![20, -29, 35, 1],
          ![22, -37, 30, 1], ![6, -2, 45, 1], ![36, 0, 0, 36], ![22, -31, 34, 1],
          ![20, -21, 39, 1], ![40, -24, 34, 2], ![17, -26, 37, 1], ![22, -21, 39, 1],
          ![6, -8, 44, 1], ![21, -3, 42, 3], ![16, -30, 34, 2], ![15, -20, 40, 1],
          ![17, -32, 34, 1], ![20, -22, 38, 2], ![21, -22, 39, 1], ![30, -29, 35, 1],
          ![22, -33, 22, 11], ![26, -30, 35, 1], ![26, -30, 34, 2], ![18, -23, 39, 1],
          ![21, -6, 42, 3], ![0, 8, 40, 8], ![23, -27, 37, 1], ![20, -36, 32, 1],
          ![18, -33, 34, 1], ![21, -33, 34, 1], ![36, -44, 24, 2], ![21, -36, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -22, 40, 1], ![32, -14, 40, 2], ![21, -35, 33, 1], ![37, 0, 0, 37],
          ![26, -23, 39, 1], ![21, -32, 35, 1], ![20, -24, 36, 4], ![21, -22, 40, 1],
          ![12, -18, 42, 1], ![24, -32, 34, 2], ![27, -18, 39, 3], ![21, -40, 30, 1],
          ![17, -18, 42, 1], ![9, -16, 43, 1], ![22, -20, 40, 2], ![31, -20, 40, 1],
          ![44, -31, 33, 1], ![36, -30, 30, 6], ![23, -43, 28, 1], ![16, -28, 38, 1],
          ![15, -24, 40, 1], ![18, -30, 37, 1], ![34, -46, 24, 2], ![42, -46, 24, 1],
          ![14, -21, 35, 7], ![20, -16, 40, 4], ![35, -25, 38, 1], ![36, -35, 33, 1],
          ![18, 15, 45, 3], ![25, -26, 39, 1], ![20, -34, 34, 2], ![34, -26, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -24, 40, 1], ![38, 0, 0, 38], ![28, -40, 31, 1], ![33, -6, 42, 3],
          ![10, -16, 44, 1], ![17, -21, 42, 1], ![52, -40, 24, 4], ![15, -16, 44, 1],
          ![40, -35, 33, 1], ![30, -34, 34, 2], ![27, -31, 37, 1], ![20, -30, 38, 1],
          ![13, -22, 42, 1], ![20, -32, 37, 1], ![12, -6, 42, 6], ![18, -22, 42, 1],
          ![16, -17, 44, 1], ![22, -24, 40, 2], ![16, -20, 43, 1], ![16, -27, 40, 1],
          ![30, -35, 35, 1], ![24, -24, 39, 3], ![46, -30, 34, 2], ![32, -27, 39, 1],
          ![22, -27, 40, 1], ![20, -20, 40, 4], ![31, -37, 34, 1], ![10, -5, 48, 1],
          ![21, -38, 34, 1], ![35, -31, 37, 1], ![14, -16, 44, 2], ![21, 0, 42, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 0, 39], ![12, -10, 46, 2], ![33, -32, 37, 1], ![22, -37, 35, 1],
          ![12, -17, 45, 1], ![25, -40, 33, 1], ![96, -32, -16, 16], ![18, -18, 36, 9],
          ![35, -30, 38, 1], ![34, -36, 34, 2], ![13, -25, 42, 1], ![20, -29, 40, 1],
          ![20, -31, 39, 1], ![36, -28, 39, 1], ![24, -16, 44, 2], ![18, -23, 43, 1],
          ![12, -21, 44, 1], ![38, -32, 36, 2], ![21, -33, 36, 3], ![16, -8, 48, 1],
          ![26, -33, 38, 1], ![41, -37, 34, 1], ![18, -12, 46, 2], ![21, -30, 40, 1],
          ![20, -26, 42, 1], ![24, -36, 24, 12], ![20, -12, 47, 1], ![16, -22, 44, 1],
          ![17, -22, 44, 1], ![31, -33, 38, 1], ![36, -46, 28, 2], ![25, -26, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -47, 29, 1], ![22, -36, 36, 2], ![25, -36, 37, 1], ![18, -33, 39, 1],
          ![63, -30, 30, 3], ![20, -20, 45, 1], ![52, -32, 32, 4], ![20, -35, 38, 1],
          ![31, -30, 40, 1], ![26, -12, 46, 2], ![21, -23, 44, 1], ![18, -15, 45, 3],
          ![20, -37, 37, 1], ![18, -26, 43, 1], ![20, -30, 40, 2], ![22, -32, 40, 1],
          ![32, -26, 42, 1], ![26, -20, 44, 2], ![21, -7, 49, 1], ![10, -17, 47, 1],
          ![19, -36, 38, 1], ![20, -16, 47, 1], ![18, -30, 36, 6], ![27, -28, 42, 1],
          ![28, -23, 44, 1], ![16, -16, 40, 8], ![35, -28, 35, 7], ![12, -23, 45, 1],
          ![38, -25, 42, 1], ![30, -30, 39, 3], ![24, -22, 44, 2], ![16, -7, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 0, 41], ![32, -34, 38, 2], ![16, -28, 43, 1], ![15, -26, 44, 1],
          ![17, -26, 44, 1], ![33, -55, 11, 11], ![44, -20, 40, 4], ![34, -36, 38, 1],
          ![0, 9, 45, 9], ![42, -64, 10, 2], ![20, -36, 39, 1], ![32, -33, 40, 1],
          ![19, -16, 48, 1], ![25, -36, 39, 1], ![12, -14, 48, 2], ![33, -24, 42, 3],
          ![23, -38, 38, 1], ![36, -20, 44, 2], ![21, -27, 44, 1], ![20, -35, 40, 1],
          ![20, -25, 45, 1], ![102, -34, -17, 17], ![20, -20, 46, 2], ![22, -43, 35, 1],
          ![12, -21, 47, 1], ![12, -8, 48, 4], ![27, -33, 39, 3], ![20, -32, 42, 1],
          ![45, -50, 28, 1], ![12, -16, 49, 1], ![12, -16, 48, 2], ![23, -28, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -32, 42, 1], ![42, 0, 0, 42], ![13, -22, 47, 1], ![23, -18, 48, 1],
          ![26, -28, 44, 1], ![21, -38, 39, 1], ![20, -8, 48, 4], ![11, -20, 48, 1],
          ![28, -28, 44, 1], ![26, -44, 34, 2], ![21, -27, 45, 1], ![22, -27, 45, 1],
          ![45, -36, 36, 3], ![37, -23, 45, 1], ![32, -34, 40, 2], ![31, -28, 44, 1],
          ![21, -20, 48, 1], ![36, -24, 44, 2], ![17, -28, 45, 1], ![36, -39, 36, 3],
          ![22, -23, 47, 1], ![5, -5, 53, 1], ![26, -42, 36, 2], ![42, -43, 35, 1],
          ![25, -20, 48, 1], ![36, -44, 32, 4], ![23, -41, 38, 1], ![32, -37, 40, 1],
          ![22, -38, 40, 1], ![15, -29, 45, 1], ![48, -30, 36, 6], ![20, -29, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -31, 44, 1], ![12, -14, 50, 2], ![7, -11, 52, 1], ![43, 0, 0, 43],
          ![42, -31, 42, 1], ![15, -6, 51, 3], ![16, -24, 40, 8], ![26, -39, 26, 13],
          ![18, -23, 48, 1], ![38, -42, 36, 2], ![32, -28, 45, 1], ![21, -32, 44, 1],
          ![22, -32, 44, 1], ![17, -26, 47, 1], ![16, -26, 46, 2], ![22, -36, 42, 1],
          ![6, -9, 51, 3], ![36, -22, 46, 2], ![22, -26, 47, 1], ![28, -25, 47, 1],
          ![27, -36, 42, 1], ![6, -10, 53, 1], ![14, -22, 48, 2], ![54, -36, 36, 3],
          ![21, -40, 40, 1], ![48, -28, 40, 4], ![30, -30, 45, 1], ![16, -25, 48, 1],
          ![42, -35, 35, 7], ![23, -37, 42, 1], ![16, -10, 52, 2], ![30, -40, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -23, 49, 1], ![24, -42, 38, 2], ![36, -24, 45, 3], ![21, -20, 50, 1],
          ![30, -35, 43, 1], ![21, -23, 49, 1], ![44, 0, 0, 44], ![18, -26, 48, 1],
          ![19, -26, 48, 1], ![108, -36, -18, 18], ![32, -48, 35, 1], ![12, -16, 52, 1],
          ![30, -27, 47, 1], ![28, -36, 43, 1], ![32, -14, 50, 2], ![26, -43, 39, 1],
          ![16, -22, 50, 1], ![22, -40, 40, 2], ![37, -42, 39, 1], ![10, -17, 52, 1],
          ![36, -33, 42, 3], ![13, -20, 51, 1], ![12, -20, 50, 2], ![26, -42, 40, 1],
          ![27, -42, 40, 1], ![24, 0, 48, 8], ![5, 4, 57, 1], ![24, -45, 36, 3],
          ![31, -20, 50, 1], ![11, -15, 53, 1], ![20, -34, 44, 2], ![22, -36, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -28, 48, 1], ![16, -26, 48, 2], ![21, -38, 43, 1], ![14, -7, 49, 7],
          ![15, -24, 50, 1], ![26, -38, 43, 1], ![36, -60, 12, 12], ![23, -40, 42, 1],
          ![20, -24, 50, 1], ![30, -34, 44, 2], ![21, -35, 45, 1], ![16, -27, 49, 1],
          ![46, -40, 40, 1], ![30, -30, 45, 3], ![40, -40, 40, 2], ![16, -25, 50, 1],
          ![26, -37, 44, 1], ![32, -30, 46, 2], ![41, -32, 45, 1], ![33, -40, 42, 1],
          ![18, -20, 52, 1], ![20, -32, 47, 1], ![18, -32, 46, 2], ![21, -30, 48, 1],
          ![36, -36, 42, 3], ![40, -44, 36, 4], ![21, -28, 49, 1], ![23, -38, 44, 1],
          ![25, -30, 48, 1], ![25, -46, 39, 1], ![44, -32, 44, 2], ![48, -39, 39, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -38, 44, 1], ![16, -2, 56, 2], ![19, -31, 48, 1], ![22, -33, 47, 1],
          ![13, -22, 52, 1], ![21, -37, 45, 1], ![24, -40, 40, 4], ![18, -22, 52, 1],
          ![28, -42, 42, 1], ![24, -24, 50, 2], ![18, -18, 45, 9], ![18, -25, 51, 1],
          ![35, -24, 50, 1], ![16, -20, 53, 1], ![46, 0, 0, 46], ![33, -42, 42, 1],
          ![36, -38, 44, 1], ![12, 18, 54, 6], ![20, -20, 53, 1], ![32, -33, 47, 1],
          ![22, -43, 42, 1], ![13, -21, 53, 1], ![14, -26, 50, 2], ![22, -17, 54, 1],
          ![33, -20, 52, 1], ![36, -4, 52, 4], ![19, -21, 53, 1], ![18, -33, 48, 1],
          ![24, -9, 54, 3], ![15, -29, 50, 1], ![28, -42, 28, 14], ![20, -29, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -42, 42, 1], ![52, -26, 46, 2], ![114, -38, -19, 19], ![30, -45, 39, 3],
          ![28, -35, 47, 1], ![25, -29, 50, 1], ![40, -32, 40, 8], ![42, -47, 39, 1],
          ![38, -31, 48, 1], ![42, -50, 36, 2], ![20, -36, 47, 1], ![20, -30, 50, 1],
          ![21, -30, 50, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Witnesses :
    Fin 28 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block027Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156_checked :
    ∀ b : Fin 28,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Block027_checked

/-- The checked finite certificate for representative 156. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative156_checked

/-- Escalation code for representative 157. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 14)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 157. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![1, 1, 2, 1], ![3, 0, 0, 3], ![2, 0, 3, 1],
          ![5, -3, 1, 2], ![4, 0, 0, 4], ![5, -6, 1, 1], ![4, -2, 4, 1], ![2, 2, 4, 2],
          ![0, 5, 5, 1], ![5, -6, 3, 1], ![1, 0, 6, 1], ![4, -7, 3, 1], ![6, 0, 0, 6],
          ![5, -5, 5, 1], ![4, -7, 4, 1], ![4, 0, 6, 2], ![9, -7, 4, 1], ![7, 0, 0, 7],
          ![7, -7, 5, 1], ![3, 3, 6, 3], ![10, -6, 2, 4], ![11, -7, 5, 1], ![9, -4, 7, 1],
          ![8, 0, 0, 8], ![10, -11, 3, 1], ![4, -5, 8, 1], ![7, -7, 7, 1], ![1, 5, 10, 1],
          ![10, -12, 2, 2], ![11, -7, 7, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 157. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![8, -4, 8, 2], ![9, -7, 8, 1], ![1, 0, 11, 1], ![5, -4, 10, 1],
          ![4, -7, 9, 1], ![4, 4, 8, 4], ![6, 0, 9, 3], ![10, -9, 8, 1], ![0, 10, 10, 2],
          ![15, -11, 6, 1], ![6, -7, 10, 1], ![5, -5, 11, 1], ![7, -11, 8, 1],
          ![10, -12, 6, 2], ![7, -6, 11, 1], ![11, 0, 0, 11], ![2, 0, 12, 2],
          ![15, -9, 3, 6], ![10, -9, 10, 1], ![12, -6, 11, 1], ![11, -15, 6, 1],
          ![8, -14, 6, 2], ![5, -4, 13, 1], ![6, -7, 12, 1], ![12, 0, 0, 12],
          ![11, -19, 2, 1], ![6, -10, 11, 1], ![5, -6, 13, 1], ![0, 1, 15, 1],
          ![10, -10, 10, 2], ![7, -11, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 157. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -15, 8, 1], ![8, -14, 8, 2], ![12, -11, 11, 1], ![13, 0, 0, 13],
          ![15, -18, 3, 3], ![1, 1, 16, 1], ![8, 0, 12, 4], ![15, -16, 8, 1],
          ![2, -1, 16, 1], ![18, -14, 8, 2], ![13, -11, 12, 1], ![12, -6, 12, 3],
          ![11, -12, 12, 1], ![20, -19, 5, 1], ![14, 0, 0, 14], ![7, -7, 15, 1],
          ![14, -14, 11, 1], ![14, -14, 10, 2], ![10, -15, 11, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 157. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Block002_checked

/-- The checked finite certificate for representative 157. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative157_checked

/-- Escalation code for representative 158. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 0)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 158. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 2, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 158. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Block000_checked

/-- The checked finite certificate for representative 158. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative158_checked

/-- Escalation code for representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 1)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 2, 1], ![2, 0, 4, 2], ![3, -2, 3, 1], ![3, 0, 6, 3], ![3, 1, 5, 1],
          ![3, -2, 5, 1], ![4, 0, 8, 4], ![3, -5, 4, 1], ![1, 1, 7, 1], ![6, -4, 6, 2],
          ![6, -5, 5, 1], ![2, 2, 8, 1], ![3, 0, 8, 1], ![4, -4, 7, 1], ![6, 0, 12, 6],
          ![5, -5, 7, 1], ![1, -1, 9, 1], ![6, 2, 10, 2], ![7, -6, 7, 1], ![7, 0, 14, 7],
          ![11, -5, 7, 1], ![9, -6, 9, 3], ![6, -4, 10, 2], ![5, -7, 8, 1],
          ![10, -6, 8, 1], ![8, 0, 16, 8], ![10, -7, 8, 1], ![5, -5, 10, 1],
          ![7, -7, 9, 1], ![11, -6, 9, 1], ![6, -10, 8, 2], ![5, -1, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 18, 9], ![2, 2, 14, 2], ![8, -9, 9, 1], ![4, -4, 12, 1], ![6, -4, 12, 1],
          ![3, -2, 13, 1], ![12, -8, 12, 4], ![9, 3, 15, 3], ![5, -6, 12, 1],
          ![12, -10, 10, 2], ![12, -9, 10, 1], ![3, -5, 13, 1], ![11, -10, 10, 1],
          ![8, -5, 13, 1], ![4, 4, 16, 2], ![3, -4, 14, 1], ![11, 0, 22, 11],
          ![6, 0, 16, 2], ![9, -6, 15, 3], ![13, -5, 13, 1], ![11, -9, 12, 1],
          ![8, -14, 9, 1], ![8, -8, 14, 2], ![11, -10, 12, 1], ![7, -7, 14, 1],
          ![12, 0, 24, 12], ![10, -11, 12, 1], ![11, -7, 14, 1], ![12, -14, 10, 1],
          ![1, 0, 17, 1], ![10, -10, 14, 2], ![7, -11, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -15, 10, 1], ![2, -2, 18, 2], ![12, -11, 13, 1], ![13, 0, 26, 13],
          ![9, -15, 12, 3], ![4, -4, 17, 1], ![12, 4, 20, 4], ![11, -14, 12, 1],
          ![7, -13, 13, 1], ![14, -12, 14, 2], ![12, -13, 13, 1], ![3, 3, 21, 3],
          ![11, -12, 14, 1], ![10, -1, 18, 1], ![14, 0, 28, 14], ![1, -1, 19, 1],
          ![3, -5, 18, 1], ![22, -10, 14, 2], ![8, -12, 15, 1], ![5, -6, 18, 1],
          ![8, -14, 14, 1], ![6, -11, 16, 1], ![18, -12, 18, 6], ![11, -11, 16, 1],
          ![11, -9, 17, 1], ![12, -8, 20, 4], ![18, -15, 13, 1], ![13, -15, 14, 1],
          ![11, -20, 10, 1], ![18, -15, 15, 3], ![10, -14, 16, 2], ![3, -4, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -7, 19, 1], ![20, -12, 16, 2], ![16, -10, 17, 1], ![11, -7, 19, 1],
          ![15, -11, 17, 1], ![12, -17, 14, 1], ![16, 0, 32, 16], ![7, -9, 19, 1],
          ![6, 6, 24, 3], ![20, -14, 16, 2], ![8, -7, 20, 1], ![8, -12, 18, 1],
          ![10, -12, 18, 1], ![11, -14, 17, 1], ![10, -10, 20, 2], ![9, 0, 24, 3],
          ![7, -13, 18, 1], ![14, -14, 18, 2], ![10, -15, 17, 1], ![17, 0, 34, 17],
          ![6, -4, 22, 1], ![21, -14, 21, 7], ![22, -12, 18, 2], ![11, -10, 20, 1],
          ![17, -13, 18, 1], ![12, -20, 16, 4], ![12, -12, 21, 3], ![11, -5, 22, 1],
          ![15, -10, 20, 1], ![17, -16, 17, 1], ![10, -2, 24, 2], ![10, -12, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -25, 10, 1], ![18, 0, 36, 18], ![16, -20, 15, 1], ![2, -2, 24, 1],
          ![15, -16, 18, 1], ![6, -9, 22, 1], ![4, 4, 28, 4], ![16, -22, 14, 1],
          ![5, -7, 23, 1], ![16, -18, 18, 2], ![12, -6, 23, 1], ![10, -10, 22, 1],
          ![15, -15, 21, 3], ![16, -19, 17, 1], ![8, -8, 24, 2], ![11, -15, 20, 1],
          ![19, 0, 38, 19], ![12, -8, 24, 2], ![8, -2, 25, 1], ![3, -3, 27, 3],
          ![7, -7, 24, 1], ![8, -10, 23, 1], ![6, -4, 26, 2], ![11, -7, 24, 1],
          ![5, -5, 25, 1], ![24, -16, 24, 8], ![20, -15, 20, 1], ![13, -20, 18, 1],
          ![7, -9, 24, 1], ![13, -24, 15, 1], ![18, 6, 30, 6], ![11, -14, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -11, 23, 1], ![10, -12, 24, 2], ![13, -12, 23, 1], ![15, -21, 18, 1],
          ![7, -13, 23, 1], ![21, -18, 21, 3], ![24, -20, 20, 4], ![11, -11, 24, 1],
          ![7, -9, 25, 1], ![24, -18, 20, 2], ![16, -1, 26, 1], ![12, -16, 22, 1],
          ![11, -12, 24, 1], ![18, -19, 20, 1], ![6, -10, 26, 2], ![11, -20, 20, 1],
          ![21, 0, 42, 21], ![22, -20, 20, 2], ![-3, 8, 29, 1], ![17, -12, 24, 1],
          ![21, -21, 19, 1], ![7, -6, 27, 1], ![16, -10, 26, 2], ![33, -15, 21, 3],
          ![13, -14, 24, 1], ![8, 8, 32, 4], ![13, -12, 25, 1], ![21, -12, 24, 1],
          ![15, -5, 27, 1], ![20, -10, 25, 1], ![6, -8, 28, 2], ![15, -17, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -11, 26, 1], ![22, 0, 44, 22], ![27, -18, 27, 9], ![25, -25, 17, 1],
          ![11, -9, 27, 1], ![17, -24, 19, 1], ![12, 0, 32, 4], ![15, -20, 22, 1],
          ![16, -20, 22, 1], ![18, -12, 30, 6], ![8, -4, 29, 1], ![7, -11, 27, 1],
          ![15, -15, 25, 1], ![12, -21, 22, 1], ![26, -10, 26, 2], ![15, -7, 28, 1],
          ![17, -21, 22, 1], ![22, -18, 24, 2], ![13, -20, 23, 1], ![23, 0, 46, 23],
          ![15, -21, 24, 3], ![10, -17, 25, 1], ![16, -28, 18, 2], ![21, 7, 35, 7],
          ![15, -17, 25, 1], ![16, -16, 28, 4], ![10, -11, 28, 1], ![30, -18, 24, 3],
          ![11, -16, 26, 1], ![11, -14, 27, 1], ![22, -20, 24, 2], ![10, -12, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -16, 26, 1], ![14, -14, 28, 2], ![8, -10, 29, 1], ![11, -15, 27, 1],
          ![7, -13, 28, 1], ![16, -30, 17, 1], ![24, 0, 48, 24], ![17, -19, 25, 1],
          ![21, -16, 26, 1], ![20, -22, 24, 2], ![12, -16, 27, 1], ![7, -9, 30, 1],
          ![17, -13, 28, 1], ![30, -21, 24, 3], ![22, -14, 28, 2], ![16, -22, 24, 1],
          ![6, -10, 30, 1], ![24, -28, 20, 2], ![20, -20, 25, 1], ![21, -25, 22, 1],
          ![6, -4, 32, 1], ![17, -12, 29, 1], ![2, 0, 34, 2], ![10, -16, 28, 1],
          ![15, -15, 30, 3], ![20, -20, 28, 4], ![12, -14, 29, 1], ![8, -12, 30, 1],
          ![10, -12, 30, 1], ![21, -12, 29, 1], ![14, -22, 26, 2], ![21, -21, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -21, 26, 1], ![22, -30, 20, 2], ![16, -21, 26, 1], ![21, -10, 30, 1],
          ![27, -13, 28, 1], ![23, -22, 25, 1], ![4, -4, 36, 4], ![8, -14, 30, 1],
          ![21, -21, 26, 1], ![24, -22, 26, 2], ![33, -18, 27, 3], ![2, -2, 34, 1],
          ![11, -9, 32, 1], ![12, -17, 29, 1], ![26, 0, 52, 26], ![15, -21, 27, 1],
          ![10, -10, 32, 1], ![18, -30, 24, 6], ![21, -14, 35, 7], ![23, -27, 23, 1],
          ![7, -11, 32, 1], ![16, -25, 25, 1], ![8, -8, 34, 2], ![16, -10, 32, 1],
          ![21, -17, 29, 1], ![24, 8, 40, 8], ![16, -27, 24, 1], ![21, -15, 30, 1],
          ![15, -3, 36, 3], ![26, -29, 22, 1], ![22, -28, 24, 2], ![17, -21, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -7, 34, 1], ![14, -26, 26, 2], ![33, -22, 33, 11], ![27, 0, 54, 27],
          ![7, -11, 33, 1], ![10, -11, 33, 1], ![28, -24, 28, 4], ![11, -14, 32, 1],
          ![18, -22, 28, 1], ![24, -26, 26, 2], ![8, -12, 33, 1], ![11, -21, 29, 1],
          ![16, -26, 26, 1], ![12, -23, 28, 1], ![6, 6, 42, 6], ![17, -23, 28, 1],
          ![7, -13, 33, 1], ![22, -24, 28, 2], ![12, -13, 33, 1], ![21, -21, 29, 1],
          ![10, -16, 32, 1], ![24, -27, 27, 3], ![20, -2, 36, 2], ![15, -16, 32, 1],
          ![17, -13, 33, 1], ![28, 0, 56, 28], ![15, -26, 27, 1], ![21, -20, 30, 1],
          ![11, -12, 34, 1], ![8, -15, 33, 1], ![2, -2, 38, 2], ![13, -25, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -12, 36, 3], ![6, -10, 36, 2], ![11, -10, 35, 1], ![13, -22, 30, 1],
          ![15, -22, 30, 1], ![13, -24, 29, 1], ![44, -20, 28, 4], ![18, -12, 36, 3],
          ![35, -15, 30, 1], ![16, -24, 30, 2], ![17, -16, 33, 1], ![21, -12, 34, 1],
          ![20, -26, 28, 1], ![16, -19, 32, 1], ![10, -12, 36, 2], ![23, -15, 33, 1],
          ![29, 0, 58, 29], ![16, -28, 28, 2], ![9, -6, 39, 3], ![25, -26, 28, 1],
          ![15, -20, 32, 1], ![20, -27, 28, 1], ![12, -22, 32, 2], ![18, -24, 30, 1],
          ![22, -14, 34, 1], ![36, -24, 36, 12], ![12, -14, 35, 1], ![21, -20, 32, 1],
          ![15, -21, 32, 1], ![12, -17, 34, 1], ![22, -22, 32, 2], ![33, -25, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -15, 35, 1], ![22, -18, 34, 2], ![16, -27, 29, 1], ![15, -15, 35, 1],
          ![27, 9, 45, 9], ![11, -10, 37, 1], ![24, -16, 40, 8], ![29, -29, 27, 1],
          ![21, -17, 34, 1], ![36, -30, 26, 2], ![10, -11, 37, 1], ![15, -18, 36, 3],
          ![31, -29, 27, 1], ![26, -27, 29, 1], ![26, -30, 28, 2], ![13, -17, 35, 1],
          ![17, -19, 34, 1], ![22, -40, 20, 2], ![20, -21, 33, 1], ![25, -31, 27, 1],
          ![21, -35, 28, 7], ![15, -22, 33, 1], ![36, -30, 30, 6], ![8, -2, 40, 1],
          ![23, -27, 30, 1], ![20, -28, 32, 4], ![20, -22, 33, 1], ![21, -24, 32, 1],
          ![17, -31, 28, 1], ![36, -27, 30, 3], ![6, -8, 40, 2], ![15, -25, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 62, 31], ![14, -14, 38, 2], ![16, -14, 37, 1], ![27, -19, 34, 1],
          ![11, -15, 37, 1], ![22, -23, 33, 1], ![40, -24, 32, 4], ![16, -22, 34, 1],
          ![9, -15, 39, 3], ![32, -20, 34, 2], ![12, -13, 38, 1], ![23, -29, 30, 1],
          ![20, -26, 32, 1], ![20, -20, 35, 1], ![22, -14, 38, 2], ![33, -30, 30, 3],
          ![13, -25, 33, 1], ![30, -22, 34, 2], ![18, -25, 33, 1], ![21, -30, 30, 1],
          ![15, -7, 40, 1], ![39, -26, 39, 13], ![24, -34, 28, 2], ![27, -26, 32, 1],
          ![13, -24, 34, 1], ![32, 0, 64, 32], ![24, -15, 39, 3], ![7, 7, 49, 7],
          ![26, -36, 26, 1], ![20, -26, 33, 1], ![14, -18, 38, 2], ![22, -24, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -11, 39, 1], ![12, 12, 48, 6], ![8, -14, 39, 1], ![17, -16, 38, 1],
          ![15, -27, 33, 1], ![10, -17, 38, 1], ![40, -28, 32, 4], ![18, -32, 30, 1],
          ![15, -17, 38, 1], ![16, -14, 40, 2], ![13, -24, 35, 1], ![13, -15, 39, 1],
          ![9, -12, 42, 3], ![16, -20, 37, 1], ![16, -24, 36, 2], ![35, -30, 30, 1],
          ![21, -26, 34, 1], ![20, -24, 36, 2], ![20, -20, 37, 1], ![33, 0, 66, 33],
          ![15, -25, 35, 1], ![16, -16, 39, 1], ![22, -28, 34, 2], ![12, -14, 40, 1],
          ![13, -14, 40, 1], ![20, -20, 40, 4], ![20, -21, 37, 1], ![26, -30, 32, 1],
          ![23, -35, 29, 1], ![10, -15, 40, 1], ![18, 0, 48, 6], ![25, -25, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -34, 30, 1], ![14, -26, 36, 2], ![16, -15, 40, 1], ![27, -27, 34, 1],
          ![25, -31, 32, 1], ![27, -18, 45, 9], ![28, -28, 36, 4], ![27, -31, 32, 1],
          ![15, -27, 35, 1], ![20, -30, 34, 2], ![38, -35, 28, 1], ![17, -29, 34, 1],
          ![16, -10, 42, 1], ![20, -21, 38, 1], ![34, 0, 68, 34], ![17, -31, 33, 1],
          ![39, -15, 39, 3], ![12, -8, 44, 2], ![13, -20, 39, 1], ![18, -22, 38, 1],
          ![25, -15, 40, 1], ![21, -24, 37, 1], ![42, -28, 42, 14], ![33, -27, 36, 3],
          ![27, -37, 29, 1], ![44, -24, 36, 4], ![16, -25, 37, 1], ![17, -23, 38, 1],
          ![23, -17, 40, 1], ![12, -19, 40, 1], ![22, -20, 40, 2], ![11, -14, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -19, 39, 1], ![34, -26, 36, 2], ![24, -42, 27, 3], ![21, -31, 34, 1],
          ![24, -34, 32, 1], ![16, -22, 39, 1], ![24, -40, 32, 8], ![15, -20, 40, 1],
          ![16, -20, 40, 1], ![24, -24, 42, 6], ![20, -30, 35, 1], ![27, -23, 38, 1],
          ![7, -13, 43, 1], ![20, -35, 32, 1], ![22, -10, 44, 2], ![22, -32, 34, 1],
          ![41, -27, 34, 1], ![30, -20, 40, 2], ![27, -26, 37, 1], ![17, -16, 42, 1],
          ![33, -30, 36, 3], ![38, -29, 34, 1], ![34, -32, 34, 2], ![15, -26, 38, 1],
          ![13, -22, 40, 1], ![20, -4, 48, 4], ![33, -20, 39, 1], ![21, -21, 42, 3],
          ![11, -12, 44, 1], ![42, -35, 35, 7], ![20, -24, 40, 2], ![27, -36, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -32, 34, 1], ![30, -50, 20, 2], ![31, -22, 39, 1], ![11, -21, 41, 1],
          ![30, -36, 32, 1], ![16, -21, 41, 1], ![36, 0, 72, 36], ![23, -34, 34, 1],
          ![23, -27, 38, 1], ![32, -40, 30, 2], ![24, -29, 37, 1], ![13, -24, 40, 1],
          ![13, -17, 43, 1], ![30, -33, 36, 3], ![4, -4, 48, 2], ![11, -20, 42, 1],
          ![21, -19, 42, 1], ![30, -32, 36, 2], ![24, -44, 27, 1], ![23, -35, 34, 1],
          ![33, 11, 55, 11], ![26, -21, 41, 1], ![12, -18, 44, 2], ![11, -5, 47, 1],
          ![33, -21, 42, 3], ![8, 8, 56, 8], ![23, -34, 35, 1], ![17, -21, 42, 1],
          ![27, -24, 40, 1], ![22, -31, 37, 1], ![32, -44, 28, 2], ![36, -42, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -20, 42, 1], ![10, -14, 46, 2], ![22, -21, 42, 1], ![37, 0, 74, 37],
          ![27, -31, 37, 1], ![13, -20, 43, 1], ![32, -36, 36, 4], ![23, -30, 38, 1],
          ![25, -35, 35, 1], ![24, -12, 46, 2], ![3, 0, 51, 3], ![21, -37, 34, 1],
          ![17, -29, 39, 1], ![20, -27, 40, 1], ![20, -20, 44, 2], ![15, -21, 43, 1],
          ![27, -37, 34, 1], ![30, -30, 42, 6], ![12, -19, 44, 1], ![5, 5, 50, 1],
          ![25, -27, 40, 1], ![16, -26, 41, 1], ![32, -38, 34, 2], ![27, -29, 39, 1],
          ![14, 14, 56, 7], ![16, -16, 48, 4], ![28, -27, 40, 1], ![13, -20, 44, 1],
          ![21, -33, 39, 3], ![20, -22, 43, 1], ![22, -30, 40, 2], ![18, -20, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -25, 42, 1], ![38, 0, 76, 38], ![24, -34, 37, 1], ![33, -45, 30, 3],
          ![11, -21, 44, 1], ![28, -40, 33, 1], ![24, -16, 48, 4], ![23, -20, 44, 1],
          ![13, -5, 49, 1], ![16, -4, 50, 2], ![11, -6, 49, 1], ![17, -26, 42, 1],
          ![16, -30, 40, 1], ![18, -19, 45, 1], ![6, -6, 54, 6], ![16, -22, 44, 1],
          ![17, -22, 44, 1], ![14, -14, 48, 2], ![16, -14, 47, 1], ![25, -30, 40, 1],
          ![23, -40, 34, 1], ![36, -33, 39, 3], ![16, -20, 46, 2], ![17, -11, 48, 1],
          ![15, -15, 47, 1], ![12, -8, 52, 4], ![21, -20, 45, 1], ![13, -4, 50, 1],
          ![7, -13, 48, 1], ![12, -16, 47, 1], ![22, -14, 48, 2], ![21, 0, 56, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 78, 39], ![10, -10, 50, 2], ![17, -16, 47, 1], ![17, -24, 44, 1],
          ![18, -32, 40, 1], ![15, -22, 45, 1], ![48, -32, 48, 16], ![27, -45, 36, 9],
          ![24, -44, 32, 1], ![40, -30, 40, 2], ![23, -34, 39, 1], ![15, -27, 43, 1],
          ![13, -25, 44, 1], ![16, -31, 41, 1], ![26, -40, 36, 2], ![21, -31, 41, 1],
          ![25, -36, 38, 1], ![14, -18, 48, 2], ![12, -12, 51, 3], ![37, -23, 43, 1],
          ![23, -25, 44, 1], ![26, -31, 41, 1], ![26, -48, 30, 2], ![16, -30, 42, 1],
          ![10, -10, 50, 1], ![36, 12, 60, 12], ![17, -24, 45, 1], ![21, -26, 44, 1],
          ![40, -30, 40, 1], ![12, -14, 49, 1], ![22, -28, 44, 2], ![23, -34, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -30, 42, 1], ![30, -22, 46, 2], ![16, -27, 44, 1], ![17, -31, 42, 1],
          ![33, -42, 36, 3], ![35, -26, 43, 1], ![20, -24, 48, 4], ![29, -39, 37, 1],
          ![21, -25, 45, 1], ![26, -24, 46, 2], ![20, -35, 40, 1], ![21, -39, 39, 3],
          ![17, -21, 47, 1], ![26, -27, 44, 1], ![30, -42, 36, 2], ![21, -37, 39, 1],
          ![33, -34, 40, 1], ![14, -26, 46, 2], ![23, -30, 43, 1], ![29, -19, 47, 1],
          ![27, -37, 39, 1], ![12, -17, 49, 1], ![42, -36, 42, 6], ![31, -35, 40, 1],
          ![13, -20, 48, 1], ![48, -40, 40, 8], ![28, -28, 49, 7], ![17, -14, 50, 1],
          ![18, -20, 48, 1], ![36, -39, 39, 3], ![22, -22, 48, 2], ![23, -27, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 82, 41], ![14, -18, 50, 2], ![22, -17, 49, 1], ![27, -31, 43, 1],
          ![17, -21, 48, 1], ![33, -22, 55, 11], ![48, -36, 40, 4], ![13, -19, 49, 1],
          ![9, 9, 63, 9], ![32, -2, 52, 2], ![33, -44, 35, 1], ![13, -22, 48, 1],
          ![15, -22, 48, 1], ![21, -36, 41, 1], ![24, -32, 44, 2], ![33, -36, 42, 3],
          ![17, -29, 45, 1], ![22, -24, 48, 2], ![24, -24, 47, 1], ![29, -34, 42, 1],
          ![23, -19, 49, 1], ![51, -34, 51, 17], ![36, -38, 40, 2], ![17, -23, 48, 1],
          ![33, -39, 39, 1], ![12, -20, 52, 4], ![30, -3, 54, 3], ![27, -29, 45, 1],
          ![35, -27, 45, 1], ![15, -26, 47, 1], ![22, -40, 40, 2], ![22, -32, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -19, 50, 1], ![42, 0, 84, 42], ![16, -16, 51, 1], ![20, -36, 42, 1],
          ![22, -36, 42, 1], ![16, -22, 49, 1], ![44, -40, 40, 4], ![21, -41, 39, 1],
          ![7, -7, 54, 1], ![-6, 16, 58, 2], ![24, -44, 37, 1], ![16, -20, 50, 1],
          ![3, -3, 57, 3], ![29, -44, 37, 1], ![34, -24, 48, 2], ![11, -15, 52, 1],
          ![25, -40, 40, 1], ![42, -42, 38, 2], ![40, -32, 43, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Witnesses :
    Fin 23 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block022Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159_checked :
    ∀ b : Fin 23,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Block022_checked

/-- The checked finite certificate for representative 159. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative159_checked

/-- Escalation code for representative 160. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 2)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 160. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 1, 1], ![4, 0, 2, 2], ![0, 1, 4, 1], ![6, 0, 3, 3], ![1, 0, 5, 1],
          ![3, 3, 5, 1], ![8, 0, 4, 4], ![3, -1, 6, 1], ![3, -4, 5, 1], ![0, 2, 8, 2],
          ![3, -1, 7, 1], ![4, -2, 7, 1], ![2, -3, 7, 1], ![-2, 9, 6, 1], ![12, 0, 6, 6],
          ![7, -4, 7, 1], ![2, 0, 9, 1], ![2, 0, 10, 2], ![5, -1, 9, 1], ![14, 0, 7, 7],
          ![4, -7, 7, 1], ![0, 3, 12, 3], ![6, 6, 10, 2], ![4, -5, 9, 1],
          ![10, -10, 5, 1], ![16, 0, 8, 8], ![3, -1, 11, 1], ![3, -2, 11, 1],
          ![4, -7, 9, 1], ![2, 1, 12, 1], ![6, -2, 12, 2], ![3, -1, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 160. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, 0, 9, 9], ![6, -8, 10, 2], ![2, -3, 12, 1], ![4, -6, 11, 1], ![3, -4, 12, 1],
          ![13, -1, 11, 1], ![0, 4, 16, 4], ![3, 0, 15, 3], ![2, 4, 14, 1],
          ![6, -2, 14, 2], ![12, -3, 12, 1], ![9, -6, 12, 1], ![10, -10, 10, 1],
          ![2, 9, 14, 1], ![8, -4, 14, 2], ![7, -8, 12, 1], ![22, 0, 11, 11],
          ![4, -6, 14, 2], ![9, 9, 15, 3], ![3, -2, 15, 1], ![8, -11, 11, 1],
          ![2, 5, 16, 1], ![-4, 18, 12, 2], ![3, -4, 15, 1], ![8, -12, 11, 1],
          ![24, 0, 12, 12], ![5, -5, 15, 1], ![8, -14, 10, 1], ![12, -15, 9, 1],
          ![13, 3, 15, 1], ![14, -8, 14, 2], ![5, -9, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 160. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -16, 9, 1], ![4, 0, 18, 2], ![15, 3, 15, 1], ![26, 0, 13, 13], ![9, -3, 18, 3],
          ![0, 1, 18, 1], ![4, 0, 20, 4], ![5, -7, 16, 1], ![7, -4, 17, 1],
          ![10, -2, 18, 2], ![10, -7, 16, 1], ![9, -12, 15, 3], ![4, -6, 17, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 160. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Block002_checked

/-- The checked finite certificate for representative 160. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative160_checked

/-- Escalation code for representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 3)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 1, 1, 1], ![2, 2, 2, 2], ![4, -3, -1, 1], ![3, 3, 3, 3], ![3, -2, 4, 1],
          ![4, -3, 4, 1], ![4, 4, 4, 4], ![3, 0, 6, 1], ![7, 1, 5, 1], ![8, -6, -2, 2],
          ![3, 0, 7, 1], ![4, -4, 6, 1], ![6, -4, 6, 1], ![8, -7, 4, 1], ![6, 6, 6, 6],
          ![4, -2, 8, 1], ![3, -5, 7, 1], ![6, -4, 8, 2], ![8, -5, 7, 1], ![7, 7, 7, 7],
          ![5, -5, 8, 1], ![12, -9, -3, 3], ![8, -6, 8, 2], ![3, -2, 10, 1],
          ![5, -2, 10, 1], ![8, 8, 8, 8], ![3, 0, 11, 1], ![5, -8, 8, 1], ![7, -4, 10, 1],
          ![6, -5, 10, 1], ![6, 0, 12, 2], ![3, 0, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 9, 9, 9], ![14, 2, 10, 2], ![10, -8, 9, 1], ![10, -10, 8, 1], ![9, -9, 9, 1],
          ![6, -11, 8, 1], ![16, -12, -4, 4], ![9, -6, 12, 3], ![7, -9, 10, 1],
          ![6, 0, 14, 2], ![6, -8, 11, 1], ![6, -10, 10, 1], ![19, -8, 8, 1],
          ![6, -9, 11, 1], ![8, -8, 12, 2], ![13, -5, 12, 1], ![11, 11, 11, 11],
          ![12, -8, 12, 2], ![12, -9, 12, 3], ![8, -12, 10, 1], ![10, -12, 10, 1],
          ![5, -2, 15, 1], ![16, -14, 8, 2], ![8, -10, 12, 1], ![13, -2, 14, 1],
          ![12, 12, 12, 12], ![7, -4, 15, 1], ![5, -5, 15, 1], ![8, -14, 10, 1],
          ![6, -10, 13, 1], ![8, -4, 16, 2], ![10, -8, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![4, -4, 16, 1], ![6, -10, 14, 2], ![8, -7, 15, 1], ![13, 13, 13, 13],
          ![9, 0, 18, 3], ![14, -14, 11, 1], ![12, -8, 16, 4], ![13, -7, 15, 1],
          ![7, -9, 15, 1], ![16, -10, 14, 2], ![14, -12, 13, 1], ![21, 3, 15, 3],
          ![6, -8, 16, 1], ![10, -10, 15, 1], ![14, 14, 14, 14], ![11, -8, 16, 1],
          ![13, -12, 14, 1], ![10, -10, 16, 2], ![10, -13, 14, 1], ![5, -5, 18, 1],
          ![8, -10, 16, 1], ![10, -12, 15, 1], ![24, -18, -6, 6], ![11, -14, 14, 1],
          ![13, -10, 16, 1], ![16, -12, 16, 4], ![11, -16, 13, 1], ![9, -7, 18, 1],
          ![16, -14, 14, 1], ![9, 0, 21, 3], ![6, -4, 20, 2], ![10, -8, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -10, 16, 1], ![10, -4, 20, 2], ![14, -3, 19, 1], ![10, -2, 20, 1],
          ![11, -15, 15, 1], ![10, -7, 19, 1], ![16, 16, 16, 16], ![11, -14, 16, 1],
          ![12, -12, 18, 3], ![6, 0, 22, 2], ![6, -9, 19, 1], ![9, -9, 19, 1],
          ![5, -7, 20, 1], ![8, -7, 20, 1], ![10, -16, 16, 2], ![18, -12, 18, 3],
          ![13, -17, 15, 1], ![14, -8, 20, 2], ![11, -20, 13, 1], ![17, 17, 17, 17],
          ![7, -9, 20, 1], ![28, -21, -7, 7], ![12, -10, 20, 2], ![9, -17, 16, 1],
          ![6, -10, 20, 1], ![12, 0, 24, 4], ![24, -21, 12, 3], ![21, -11, 18, 1],
          ![13, -19, 15, 1], ![10, -13, 19, 1], ![6, 0, 24, 2], ![9, -9, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -18, 14, 1], ![18, 18, 18, 18], ![9, -14, 19, 1], ![18, -18, 16, 1],
          ![11, -16, 18, 1], ![14, -14, 19, 1], ![28, 4, 20, 4], ![15, -12, 20, 1],
          ![16, -16, 18, 1], ![20, -16, 18, 2], ![4, -3, 24, 1], ![13, -20, 16, 1],
          ![12, -6, 24, 3], ![23, -12, 19, 1], ![20, -20, 16, 2], ![18, -20, 16, 1],
          ![19, 19, 19, 19], ![18, -18, 18, 2], ![10, -15, 20, 1], ![9, -15, 21, 3],
          ![13, -13, 21, 1], ![14, -3, 24, 1], ![12, -22, 16, 2], ![5, -7, 24, 1],
          ![16, -24, 14, 1], ![32, -24, -8, 8], ![10, -18, 19, 1], ![5, -8, 24, 1],
          ![5, -5, 25, 1], ![6, -11, 23, 1], ![18, -12, 24, 6], ![13, -17, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -20, 18, 1], ![14, -18, 20, 2], ![14, -19, 19, 1], ![5, -7, 25, 1],
          ![15, -8, 24, 1], ![24, -15, 21, 3], ![12, 0, 28, 4], ![19, -19, 19, 1],
          ![9, -13, 23, 1], ![12, -16, 22, 2], ![8, -5, 26, 1], ![13, -3, 26, 1],
          ![7, -9, 25, 1], ![25, -18, 19, 1], ![12, -20, 20, 2], ![10, -12, 24, 1],
          ![21, 21, 21, 21], ![38, -16, 16, 2], ![10, -10, 25, 1], ![19, -13, 23, 1],
          ![9, -13, 24, 1], ![18, -18, 21, 1], ![12, -18, 22, 2], ![15, -15, 24, 3],
          ![19, -23, 18, 1], ![16, -16, 24, 4], ![11, -16, 23, 1], ![11, -9, 26, 1],
          ![5, -3, 28, 1], ![26, -11, 23, 1], ![26, -10, 24, 2], ![16, -14, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -17, 23, 1], ![22, 22, 22, 22], ![36, -27, -9, 9], ![25, -20, 20, 1],
          ![19, -14, 24, 1], ![18, -12, 25, 1], ![24, -16, 24, 4], ![20, -22, 20, 1],
          ![9, -12, 26, 1], ![24, -18, 24, 6], ![4, -7, 28, 1], ![16, -28, 16, 1],
          ![14, -12, 26, 1], ![8, -13, 26, 1], ![16, -24, 20, 2], ![15, -17, 24, 1],
          ![13, -13, 26, 1], ![20, -24, 20, 2], ![14, -7, 28, 1], ![23, 23, 23, 23],
          ![9, -6, 30, 3], ![11, -20, 23, 1], ![10, -4, 30, 2], ![21, -14, 28, 7],
          ![6, -10, 28, 1], ![32, -28, 16, 4], ![25, -18, 23, 1], ![15, -6, 30, 3],
          ![15, -17, 25, 1], ![6, -11, 28, 1], ![16, -20, 24, 2], ![11, -11, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -12, 26, 1], ![26, -4, 28, 2], ![18, -27, 19, 1], ![9, -12, 28, 1],
          ![11, -9, 29, 1], ![14, -22, 23, 1], ![24, 24, 24, 24], ![14, -12, 28, 1],
          ![13, -19, 25, 1], ![14, -8, 30, 2], ![24, -19, 24, 1], ![17, -19, 25, 1],
          ![15, -27, 20, 1], ![9, 0, 33, 3], ![10, -10, 30, 2], ![19, -12, 28, 1],
          ![7, -9, 30, 1], ![16, -28, 20, 2], ![10, -12, 29, 1], ![18, -18, 26, 1],
          ![19, -13, 28, 1], ![10, -15, 28, 1], ![12, -20, 26, 2], ![9, -13, 29, 1],
          ![15, -24, 24, 3], ![16, -8, 32, 4], ![14, -23, 24, 1], ![19, -19, 26, 1],
          ![11, -16, 28, 1], ![9, -14, 29, 1], ![20, -16, 28, 2], ![21, -12, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -12, 30, 1], ![8, -8, 32, 2], ![18, -22, 25, 1], ![16, -24, 24, 1],
          ![23, -29, 20, 1], ![14, -9, 31, 1], ![12, -20, 28, 4], ![25, -23, 24, 1],
          ![21, -24, 24, 1], ![16, -14, 30, 2], ![18, -15, 30, 3], ![14, -18, 28, 1],
          ![8, -14, 30, 1], ![25, -22, 25, 1], ![26, 26, 26, 26], ![29, -13, 28, 1],
          ![25, -30, 20, 1], ![18, 0, 36, 6], ![28, -21, 28, 7], ![11, -15, 30, 1],
          ![15, -17, 29, 1], ![8, -13, 31, 1], ![28, -28, 22, 2], ![15, -5, 33, 1],
          ![13, -13, 31, 1], ![24, -16, 32, 8], ![14, -18, 29, 1], ![16, -20, 28, 1],
          ![9, 0, 36, 3], ![20, -33, 19, 1], ![26, -14, 30, 2], ![23, -14, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -19, 29, 1], ![14, -18, 30, 2], ![44, -33, -11, 11], ![27, 27, 27, 27],
          ![13, -15, 31, 1], ![10, -10, 33, 1], ![32, -20, 28, 4], ![15, -28, 24, 1],
          ![24, -24, 26, 1], ![28, -24, 26, 2], ![18, -15, 31, 1], ![15, -27, 25, 1],
          ![10, -8, 34, 1], ![6, -5, 35, 1], ![42, 6, 30, 6], ![9, 1, 36, 1],
          ![9, -17, 31, 1], ![12, -16, 32, 2], ![8, -15, 32, 1], ![17, -19, 30, 1],
          ![13, -15, 32, 1], ![30, -24, 27, 3], ![20, -20, 30, 2], ![11, -20, 30, 1],
          ![19, -17, 31, 1], ![28, 28, 28, 28], ![18, -15, 32, 1], ![19, -27, 26, 1],
          ![13, -7, 35, 1], ![18, -18, 31, 1], ![22, -16, 32, 2], ![11, -19, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -30, 24, 3], ![26, -24, 28, 2], ![16, -19, 31, 1], ![11, -15, 33, 1],
          ![15, -25, 28, 1], ![6, -10, 35, 1], ![20, -20, 32, 4], ![27, -27, 27, 3],
          ![13, -22, 30, 1], ![20, -26, 28, 2], ![14, -24, 29, 1], ![18, -22, 30, 1],
          ![6, -8, 36, 1], ![19, -24, 29, 1], ![10, -10, 36, 2], ![25, -25, 28, 1],
          ![29, 29, 29, 29], ![16, -20, 32, 2], ![18, -33, 24, 3], ![25, -33, 23, 1],
          ![11, -9, 36, 1], ![34, -34, 21, 1], ![20, -24, 30, 2], ![8, -10, 36, 1],
          ![13, -20, 32, 1], ![48, -36, -12, 12], ![14, -18, 33, 1], ![17, -24, 30, 1],
          ![18, -24, 30, 1], ![24, -13, 34, 1], ![22, -28, 28, 2], ![30, -32, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -13, 34, 1], ![26, -20, 32, 2], ![10, -17, 34, 1], ![15, -25, 30, 1],
          ![27, -18, 36, 9], ![10, -15, 35, 1], ![32, -24, 32, 8], ![21, -23, 31, 1],
          ![21, -25, 30, 1], ![22, -32, 26, 2], ![14, -24, 31, 1], ![21, -27, 30, 3],
          ![15, -18, 34, 1], ![19, -24, 31, 1], ![18, -14, 36, 2], ![19, -12, 36, 1],
          ![9, -14, 36, 1], ![32, -28, 28, 2], ![19, -28, 29, 1], ![13, -25, 31, 1],
          ![21, 0, 42, 7], ![18, -25, 31, 1], ![18, 0, 42, 6], ![20, -30, 28, 1],
          ![19, -19, 34, 1], ![12, -8, 40, 4], ![14, -22, 33, 1], ![23, -25, 31, 1],
          ![19, -29, 29, 1], ![18, -24, 33, 3], ![20, -16, 36, 2], ![34, -28, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 31, 31, 31], ![36, -20, 32, 2], ![28, -33, 26, 1], ![15, -23, 33, 1],
          ![13, -25, 32, 1], ![28, -25, 31, 1], ![20, -8, 40, 4], ![17, -19, 35, 1],
          ![18, -30, 30, 3], ![28, -6, 38, 2], ![14, -8, 39, 1], ![13, -22, 34, 1],
          ![15, -22, 34, 1], ![15, -20, 35, 1], ![20, -4, 40, 2], ![57, -24, 24, 3],
          ![23, -29, 30, 1], ![22, -30, 30, 2], ![18, -28, 31, 1], ![18, -18, 36, 1],
          ![19, -12, 38, 1], ![52, -39, -13, 13], ![20, -14, 38, 2], ![20, -30, 30, 1],
          ![19, -23, 34, 1], ![32, 32, 32, 32], ![18, -27, 33, 3], ![49, 7, 35, 7],
          ![19, -19, 36, 1], ![13, -22, 35, 1], ![22, -28, 32, 2], ![21, -19, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -15, 38, 1], ![24, -24, 36, 6], ![10, -13, 39, 1], ![21, -24, 34, 1],
          ![11, -16, 38, 1], ![14, -13, 39, 1], ![12, 0, 44, 4], ![19, -33, 29, 1],
          ![16, -16, 38, 1], ![12, -18, 38, 2], ![26, -19, 36, 1], ![9, -17, 38, 1],
          ![39, -15, 36, 3], ![14, -17, 38, 1], ![18, -18, 38, 2], ![10, -12, 40, 1],
          ![14, -22, 36, 1], ![10, -14, 40, 2], ![18, -24, 35, 1], ![33, 33, 33, 33],
          ![19, -22, 36, 1], ![19, -28, 33, 1], ![16, -14, 40, 2], ![36, -30, 30, 1],
          ![18, -30, 32, 1], ![20, -32, 32, 4], ![16, -25, 35, 1], ![15, -27, 34, 1],
          ![8, -14, 40, 1], ![20, -25, 35, 1], ![36, -24, 36, 6], ![21, -23, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -17, 39, 1], ![26, -34, 30, 2], ![18, -10, 41, 1], ![16, -24, 36, 1],
          ![11, -20, 38, 1], ![36, -27, 36, 9], ![28, -16, 40, 4], ![19, -28, 34, 1],
          ![20, -28, 34, 1], ![22, -40, 26, 2], ![34, -42, 23, 1], ![20, -20, 38, 1],
          ![13, -25, 36, 1], ![28, -23, 36, 1], ![34, 34, 34, 34], ![11, -19, 39, 1],
          ![24, -36, 30, 3], ![14, -18, 40, 2], ![16, -19, 39, 1], ![21, -29, 34, 1],
          ![13, -17, 40, 1], ![21, -34, 31, 1], ![56, -42, -14, 14], ![30, -36, 30, 3],
          ![29, -24, 36, 1], ![24, -20, 40, 4], ![26, -29, 34, 1], ![29, -38, 28, 1],
          ![33, -23, 36, 1], ![28, -27, 35, 1], ![18, -34, 32, 2], ![13, -25, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -23, 38, 1], ![12, -20, 40, 2], ![15, -6, 45, 3], ![17, -29, 35, 1],
          ![13, -19, 40, 1], ![6, -11, 43, 1], ![24, 0, 48, 8], ![9, -17, 41, 1],
          ![23, -29, 35, 1], ![48, -42, 24, 6], ![13, -22, 39, 1], ![16, -28, 36, 1],
          ![11, -20, 40, 1], ![18, -22, 39, 1], ![42, -22, 36, 2], ![19, -17, 41, 1],
          ![25, -40, 28, 1], ![26, -38, 30, 2], ![18, -35, 32, 1], ![15, -25, 38, 1],
          ![24, -30, 36, 3], ![18, -18, 41, 1], ![20, -26, 38, 2], ![19, -29, 36, 1],
          ![11, -19, 41, 1], ![12, 0, 48, 4], ![21, -18, 41, 1], ![39, -6, 42, 3],
          ![21, -41, 28, 1], ![21, 0, 49, 7], ![18, -18, 42, 2], ![15, -22, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -3, 46, 1], ![50, -36, 28, 2], ![10, -15, 43, 1], ![25, -33, 34, 1],
          ![20, -22, 40, 1], ![18, -32, 35, 1], ![36, 36, 36, 36], ![15, -12, 44, 1],
          ![25, -35, 33, 1], ![18, -28, 38, 2], ![11, -16, 43, 1], ![21, -34, 34, 1],
          ![18, -12, 44, 1], ![21, -12, 45, 3], ![36, -36, 32, 2], ![21, -15, 43, 1],
          ![9, -14, 44, 1], ![22, -32, 36, 2], ![38, -35, 32, 1], ![17, -24, 40, 1],
          ![33, -22, 44, 11], ![18, -30, 37, 1], ![28, -28, 38, 2], ![11, -8, 46, 1],
          ![15, -15, 45, 3], ![56, 8, 40, 8], ![10, -18, 43, 1], ![25, -28, 38, 1],
          ![15, -27, 39, 1], ![18, -27, 39, 1], ![30, -24, 40, 2], ![24, -42, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -34, 34, 1], ![32, -32, 36, 2], ![23, -40, 31, 1], ![37, 37, 37, 37],
          ![39, -29, 36, 1], ![33, -42, 29, 1], ![40, -32, 36, 4], ![23, -33, 36, 1],
          ![53, -34, 30, 1], ![8, -6, 48, 2], ![18, -30, 39, 3], ![21, -30, 38, 1],
          ![23, -42, 30, 1], ![15, -20, 43, 1], ![26, -40, 32, 2], ![28, -42, 30, 1],
          ![10, -18, 44, 1], ![24, -12, 48, 6], ![16, -29, 39, 1], ![19, -29, 39, 1],
          ![24, -34, 36, 1], ![26, -24, 41, 1], ![46, -24, 38, 2], ![23, -27, 40, 1],
          ![28, -28, 42, 7], ![40, -40, 32, 4], ![14, -19, 44, 1], ![29, -34, 36, 1],
          ![30, -24, 42, 3], ![18, -35, 36, 1], ![36, -40, 32, 2], ![13, -17, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -38, 34, 1], ![38, 38, 38, 38], ![31, -24, 41, 1], ![12, -12, 48, 3],
          ![10, -8, 48, 1], ![28, -35, 36, 1], ![36, -36, 36, 4], ![17, -29, 40, 1],
          ![19, -27, 41, 1], ![20, -30, 40, 2], ![28, -37, 35, 1], ![21, -39, 34, 1],
          ![19, -23, 43, 1], ![20, -33, 38, 1], ![18, -30, 42, 6], ![33, -35, 36, 1],
          ![13, -19, 45, 1], ![26, -26, 42, 2], ![18, -28, 41, 1], ![23, -35, 37, 1],
          ![20, -30, 40, 1], ![24, -21, 45, 3], ![28, -6, 48, 2], ![19, -37, 36, 1],
          ![18, -22, 44, 1], ![24, -44, 32, 4], ![15, -20, 45, 1], ![26, -30, 40, 1],
          ![31, -41, 33, 1], ![16, -25, 43, 1], ![10, -14, 48, 2], ![42, -28, 42, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 39, 39, 39], ![32, -48, 28, 2], ![20, -33, 39, 1], ![18, -18, 46, 1],
          ![9, -13, 48, 1], ![24, -33, 39, 1], ![64, -48, -16, 16], ![27, 0, 54, 9],
          ![25, -25, 43, 1], ![20, -36, 38, 2], ![24, -23, 44, 1], ![20, -32, 40, 1],
          ![19, -24, 44, 1], ![16, -5, 50, 1], ![10, -16, 48, 2], ![31, -38, 36, 1],
          ![13, -20, 46, 1], ![10, -10, 50, 2], ![42, -42, 33, 3], ![21, -36, 38, 1],
          ![19, -27, 43, 1], ![26, -39, 36, 1], ![12, -22, 46, 2], ![26, -36, 38, 1],
          ![7, -9, 50, 1], ![36, -24, 48, 12], ![24, -27, 43, 1], ![35, -33, 39, 1],
          ![11, -16, 48, 1], ![15, -28, 43, 1], ![26, -34, 40, 2], ![31, -36, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -37, 38, 1], ![32, -40, 36, 2], ![18, -24, 45, 1], ![18, -34, 40, 1],
          ![39, -21, 45, 3], ![34, -23, 44, 1], ![28, -36, 40, 4], ![19, -22, 46, 1],
          ![29, -37, 38, 1], ![28, -38, 38, 2], ![18, -27, 44, 1], ![21, -27, 45, 3],
          ![28, -34, 40, 1], ![26, -15, 48, 1], ![10, -14, 50, 2], ![23, -33, 41, 1],
          ![25, -38, 38, 1], ![30, -16, 48, 2], ![34, -37, 38, 1], ![21, -23, 46, 1],
          ![15, -28, 44, 1], ![20, -37, 39, 1], ![48, -30, 42, 6], ![14, -24, 46, 1],
          ![16, -24, 46, 1], ![24, 0, 56, 8], ![56, -49, 28, 7], ![24, -28, 44, 1],
          ![31, -33, 41, 1], ![42, -36, 39, 3], ![38, -38, 38, 2], ![11, -20, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 41, 41, 41], ![18, -26, 46, 2], ![28, -9, 50, 1], ![17, -14, 50, 1],
          ![31, -25, 45, 1], ![44, -33, 44, 11], ![24, -32, 44, 4], ![30, -28, 44, 1],
          ![63, 9, 45, 9], ![16, -10, 52, 2], ![29, -38, 39, 1], ![25, -40, 38, 1],
          ![23, -37, 40, 1], ![19, -32, 43, 1], ![26, -6, 52, 2], ![18, -24, 48, 3],
          ![25, -20, 48, 1], ![14, -18, 50, 2], ![24, -39, 39, 1], ![14, -22, 48, 1],
          ![31, -29, 44, 1], ![68, -51, -17, 17], ![50, -36, 38, 2], ![17, -29, 45, 1],
          ![21, -41, 38, 1], ![24, -40, 40, 4], ![30, -30, 45, 3], ![24, -44, 36, 1],
          ![23, -29, 45, 1], ![14, -23, 48, 1], ![20, -24, 48, 2], ![24, -22, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -41, 38, 1], ![42, 42, 42, 42], ![20, -23, 48, 1], ![16, -28, 46, 1],
          ![18, -32, 44, 1], ![21, -30, 45, 1], ![76, -32, 32, 4], ![23, -32, 44, 1],
          ![13, -19, 50, 1], ![20, -20, 50, 2], ![25, -30, 45, 1], ![17, -19, 50, 1],
          ![33, -24, 48, 3], ![40, -45, 35, 1], ![38, -26, 46, 2], ![23, -15, 51, 1],
          ![19, -29, 46, 1], ![18, -26, 48, 2], ![26, -38, 41, 1], ![39, -36, 42, 3],
          ![21, -35, 43, 1], ![24, -29, 46, 1], ![36, -36, 42, 2], ![25, -35, 43, 1],
          ![20, -20, 50, 1], ![24, -36, 44, 4], ![25, -22, 49, 1], ![18, -30, 46, 1],
          ![29, -33, 44, 1], ![25, -42, 39, 1], ![30, -30, 48, 6], ![23, -30, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -33, 43, 1], ![38, -46, 36, 2], ![14, -19, 51, 1], ![43, 43, 43, 43],
          ![26, -20, 50, 1], ![30, -39, 42, 3], ![32, -32, 48, 8], ![39, -26, 52, 13],
          ![18, -22, 50, 1], ![22, -32, 46, 2], ![30, -32, 45, 1], ![35, -17, 50, 1],
          ![31, -34, 44, 1], ![31, -36, 43, 1], ![22, -18, 52, 2], ![23, -22, 50, 1],
          ![15, -15, 54, 3], ![10, -6, 56, 2], ![36, -29, 46, 1], ![25, -42, 40, 1],
          ![15, -28, 48, 1], ![18, -34, 45, 1], ![52, -22, 46, 2], ![24, -30, 48, 3],
          ![24, -32, 46, 1], ![52, -20, 48, 4], ![11, -16, 53, 1], ![17, -24, 50, 1],
          ![28, -14, 56, 7], ![29, -54, 31, 1], ![32, -28, 48, 2], ![43, -45, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -32, 46, 1], ![18, -34, 46, 2], ![30, -36, 45, 3], ![21, -35, 45, 1],
          ![11, -14, 54, 1], ![16, -25, 50, 1], ![44, 44, 44, 44], ![23, -37, 44, 1],
          ![23, -27, 49, 1], ![72, -54, -18, 18], ![16, -23, 51, 1], ![25, -27, 49, 1],
          ![16, -30, 48, 1], ![15, -28, 49, 1], ![50, -40, 40, 2], ![21, -23, 51, 1],
          ![25, -25, 50, 1], ![38, -28, 48, 2], ![26, -25, 50, 1], ![26, -34, 46, 1],
          ![33, -42, 42, 3], ![34, -42, 41, 1], ![36, -24, 50, 2], ![43, -42, 40, 1],
          ![29, -34, 46, 1], ![48, -32, 48, 8], ![41, -50, 35, 1], ![39, -30, 48, 3],
          ![21, -29, 49, 1], ![10, -17, 54, 1], ![40, -44, 40, 2], ![23, -37, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -17, 54, 1], ![18, -24, 52, 2], ![31, -40, 43, 1], ![21, -35, 49, 7],
          ![38, -44, 40, 1], ![26, -39, 44, 1], ![48, -36, 48, 12], ![35, -38, 44, 1],
          ![21, -41, 43, 1], ![8, -14, 56, 2], ![26, -41, 43, 1], ![35, -25, 50, 1],
          ![31, -39, 44, 1], ![33, -48, 39, 3], ![32, -56, 32, 2], ![20, -18, 54, 1],
          ![11, -19, 54, 1], ![28, -24, 52, 2], ![34, -39, 44, 1], ![17, -29, 50, 1],
          ![13, -13, 56, 1], ![14, -27, 51, 1], ![16, -26, 52, 2], ![19, -27, 51, 1],
          ![27, -21, 54, 3], ![32, -48, 40, 4], ![36, -41, 43, 1], ![23, -39, 45, 1],
          ![40, -30, 48, 1], ![24, -27, 51, 1], ![30, -34, 48, 2], ![48, -42, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, -30, 48, 1], ![26, -26, 52, 2], ![18, -28, 51, 1], ![41, -25, 50, 1],
          ![13, -15, 56, 1], ![49, -42, 41, 1], ![40, -48, 40, 4], ![25, -43, 43, 1],
          ![26, -38, 46, 1], ![28, -14, 56, 2], ![27, 0, 63, 9], ![25, -23, 53, 1],
          ![19, -33, 49, 1], ![16, -29, 51, 1], ![46, 46, 46, 46], ![23, -42, 44, 1],
          ![21, -29, 51, 1], ![18, -12, 60, 6], ![26, -35, 48, 1], ![21, -39, 46, 1],
          ![15, -25, 53, 1], ![11, -20, 55, 1], ![22, -40, 46, 2], ![29, -33, 49, 1],
          ![5, -2, 60, 1], ![20, -8, 60, 4], ![18, -30, 51, 1], ![21, -36, 48, 1],
          ![30, -24, 54, 3], ![38, -29, 50, 1], ![42, -28, 56, 14], ![26, -36, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -38, 46, 1], ![12, -20, 56, 2], ![76, -57, -19, 19], ![54, -30, 48, 3],
          ![14, -24, 54, 1], ![28, -19, 55, 1], ![64, -56, 32, 8], ![19, -24, 54, 1],
          ![21, -18, 56, 1], ![50, -36, 46, 2], ![13, -22, 55, 1], ![31, -45, 43, 1],
          ![35, -43, 44, 1], ![18, -22, 55, 1], ![30, -12, 60, 6], ![26, -44, 44, 1],
          ![29, -23, 54, 1], ![30, -34, 50, 2], ![33, -42, 45, 1], ![47, 47, 47, 47],
          ![31, -44, 44, 1], ![42, -9, 57, 3], ![12, -22, 56, 2], ![20, -38, 48, 1],
          ![39, -23, 53, 1], ![32, -40, 48, 4], ![56, -33, 46, 1], ![11, -15, 58, 1],
          ![28, -34, 50, 1], ![38, -42, 45, 1], ![22, -22, 56, 2], ![31, -24, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -6, 60, 3], ![48, -24, 52, 2], ![18, -24, 55, 1], ![23, -33, 51, 1],
          ![23, -37, 49, 1], ![56, -35, 49, 7], ![52, -8, 56, 4], ![33, -45, 45, 3],
          ![34, -38, 48, 1], ![36, -54, 38, 2], ![28, -33, 51, 1], ![15, -25, 55, 1],
          ![55, -50, 38, 1], ![46, -48, 41, 1], ![18, -24, 56, 2], ![40, -22, 54, 1],
          ![23, -43, 46, 1], ![22, -18, 58, 2], ![30, -21, 57, 3], ![44, -44, 44, 1],
          ![19, -28, 54, 1], ![34, -28, 53, 1], ![28, -44, 46, 2], ![33, 0, 66, 11],
          ![35, -35, 50, 1], ![48, 48, 48, 48], ![30, -38, 49, 1], ![25, -28, 54, 1],
          ![14, -24, 56, 1], ![20, -37, 50, 1], ![28, -24, 56, 2], ![19, -24, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -39, 49, 1], ![26, -38, 50, 2], ![34, -38, 49, 1], ![29, -44, 46, 1],
          ![33, -42, 48, 3], ![20, -27, 55, 1], ![28, -16, 60, 4], ![13, -25, 56, 1],
          ![36, -40, 48, 1], ![48, -38, 48, 2], ![19, -32, 53, 1], ![36, -36, 54, 9],
          ![31, -41, 48, 1], ![13, -10, 61, 1], ![34, -38, 50, 2], ![23, -25, 56, 1],
          ![23, -45, 46, 1], ![30, -54, 40, 2], ![52, -39, 52, 13], ![31, -29, 54, 1],
          ![24, -42, 48, 1], ![14, -18, 59, 1], ![18, 0, 66, 6], ![19, -33, 53, 1],
          ![19, -37, 51, 1], ![20, -20, 60, 4], ![24, -37, 51, 1], ![17, -29, 55, 1],
          ![25, -33, 53, 1], ![18, -27, 57, 3], ![38, -24, 56, 2], ![33, -27, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 49, 49, 49], ![14, -18, 60, 2], ![34, -32, 53, 1], ![41, -39, 49, 1],
          ![13, -25, 57, 1], ![45, -38, 49, 1], ![32, -56, 40, 4], ![29, -43, 48, 1],
          ![27, -27, 57, 3], ![20, -24, 58, 2], ![21, -30, 55, 1], ![16, -28, 56, 1],
          ![18, -28, 56, 1], ![24, -19, 59, 1], ![36, -36, 52, 2], ![15, -21, 60, 3],
          ![28, -32, 54, 1], ![38, -26, 56, 2], ![32, -29, 55, 1], ![19, -33, 54, 1],
          ![30, -32, 54, 1], ![33, -38, 51, 1], ![20, -30, 56, 2], ![23, -17, 60, 1],
          ![25, -33, 54, 1], ![24, -40, 52, 4], ![24, -21, 60, 3], ![33, -32, 54, 1],
          ![29, -39, 51, 1], ![13, -22, 59, 1], ![18, -26, 58, 2], ![31, -39, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -35, 53, 1], ![30, -48, 48, 6], ![18, -32, 55, 1], ![28, -48, 46, 1],
          ![24, -34, 54, 1], ![23, -40, 51, 1], ![32, -16, 64, 8], ![35, -35, 56, 7],
          ![16, -20, 60, 1], ![28, -46, 48, 2], ![36, -39, 51, 1], ![29, -34, 54, 1],
          ![54, -36, 54, 9], ![31, -36, 53, 1], ![38, -38, 52, 2], ![19, -37, 53, 1],
          ![36, -28, 56, 1], ![22, -32, 56, 2], ![10, -2, 65, 1], ![39, -51, 45, 3],
          ![43, -49, 45, 1], ![18, -18, 61, 1], ![18, -28, 58, 2], ![29, -37, 53, 1],
          ![77, 11, 55, 11], ![40, -32, 56, 4], ![34, -49, 46, 1], ![19, -27, 58, 1],
          ![15, -22, 60, 1], ![18, -34, 55, 1], ![42, -24, 60, 6], ![19, -32, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -19, 61, 1], ![16, -24, 60, 2], ![18, -30, 57, 1], ![24, -32, 56, 1],
          ![40, -42, 50, 1], ![33, -60, 39, 3], ![16, -16, 64, 4], ![19, -28, 58, 1],
          ![20, -28, 58, 1], ![36, -44, 50, 2], ![45, -50, 45, 1], ![28, -44, 50, 1],
          ![21, -35, 55, 1], ![34, -47, 48, 1], ![32, -48, 48, 2], ![23, -33, 56, 1],
          ![51, 51, 51, 51], ![46, -58, 40, 2], ![28, -37, 54, 1], ![17, -24, 60, 1],
          ![23, -43, 51, 1], ![26, -43, 51, 1], ![28, -18, 62, 2], ![21, -27, 60, 3],
          ![29, -48, 48, 1], ![24, -40, 56, 8], ![26, -45, 50, 1], ![21, -34, 56, 1],
          ![24, -38, 54, 1], ![30, -45, 50, 1], ![50, -46, 48, 2], ![16, -30, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -34, 56, 1], ![42, -48, 48, 2], ![84, -63, -21, 21], ![30, -38, 54, 1],
          ![34, -28, 58, 1], ![26, -44, 51, 1], ![32, -28, 60, 4], ![18, -20, 62, 1],
          ![26, -30, 58, 1], ![36, -30, 60, 6], ![31, -44, 51, 1], ![25, -37, 55, 1],
          ![21, -41, 53, 1], ![35, -40, 53, 1], ![28, -36, 56, 2], ![23, -20, 62, 1],
          ![29, -39, 54, 1], ![16, -28, 60, 2], ![30, -37, 55, 1], ![21, -29, 59, 1],
          ![27, -51, 48, 3], ![24, -17, 63, 1], ![50, -44, 50, 2], ![31, -25, 60, 1],
          ![33, -37, 55, 1], ![52, 52, 52, 52], ![26, -29, 59, 1], ![18, -30, 60, 3],
          ![13, -25, 61, 1], ![38, -54, 45, 1], ![58, -26, 56, 2], ![25, -27, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -29, 59, 1], ![50, -60, 40, 2], ![11, -20, 63, 1], ![45, -47, 49, 1],
          ![29, -49, 49, 1], ![28, -27, 60, 1], ![36, 0, 72, 12], ![23, -39, 55, 1],
          ![19, -33, 58, 1], ![56, -42, 56, 14], ![30, -27, 60, 1], ![35, -55, 45, 1],
          ![41, -41, 53, 1], ![72, -63, 36, 9], ![22, -30, 60, 2], ![17, -29, 60, 1],
          ![29, -43, 53, 1], ![30, -34, 58, 2], ![32, -39, 55, 1], ![29, -33, 58, 1],
          ![23, -29, 60, 1], ![30, -33, 58, 1], ![16, -26, 62, 2], ![11, -19, 64, 1],
          ![63, -33, 54, 3], ![56, -56, 44, 4], ![16, -19, 64, 1], ![13, -25, 62, 1],
          ![16, -30, 60, 1], ![30, -40, 55, 1], ![30, -10, 66, 2], ![39, -57, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -18, 64, 1], ![26, -26, 62, 2], ![18, -28, 61, 1], ![53, 53, 53, 53],
          ![21, -39, 56, 1], ![24, -39, 56, 1], ![48, -32, 64, 16], ![35, -42, 54, 1],
          ![25, -35, 58, 1], ![28, -36, 58, 2], ![30, -39, 57, 3], ![25, -33, 59, 1],
          ![16, -14, 66, 1], ![28, -25, 62, 1], ![32, -40, 56, 2], ![19, -29, 61, 1],
          ![26, -50, 50, 1], ![18, 0, 72, 6], ![40, -33, 58, 1], ![21, -36, 58, 1],
          ![23, -40, 56, 1], ![21, -34, 59, 1], ![40, -66, 38, 2], ![18, -32, 60, 1],
          ![20, -32, 60, 1], ![52, -28, 60, 4], ![26, -34, 59, 1], ![15, -25, 63, 1],
          ![27, -27, 63, 3], ![34, -33, 59, 1], ![46, -28, 60, 2], ![31, -44, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -40, 56, 1], ![22, -38, 58, 2], ![11, -20, 65, 1], ![75, -54, 42, 3],
          ![21, -14, 70, 7], ![14, -17, 66, 1], ![28, -36, 60, 4], ![19, -23, 64, 1],
          ![36, -44, 54, 1], ![88, -66, -22, 22], ![34, -34, 59, 1], ![36, -36, 58, 1],
          ![38, -40, 56, 1], ![46, -48, 51, 1], ![54, 54, 54, 54], ![14, -24, 64, 1],
          ![16, -24, 64, 1], ![26, -30, 62, 2], ![23, -40, 57, 1], ![18, -34, 60, 1],
          ![24, -42, 56, 1], ![27, -42, 57, 3], ![20, -20, 66, 2], ![31, -55, 48, 1],
          ![29, -42, 56, 1], ![64, -40, 56, 8], ![46, -39, 56, 1], ![18, -30, 62, 1],
          ![28, -34, 60, 1], ![30, -23, 64, 1], ![30, -56, 48, 2], ![23, -30, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![54, -54, 48, 3], ![48, -48, 52, 2], ![20, -35, 60, 1], ![25, -37, 59, 1],
          ![23, -43, 56, 1], ![26, -43, 56, 1], ![56, -48, 52, 4], ![33, -48, 54, 3],
          ![25, -45, 55, 1], ![36, -30, 62, 2], ![30, -37, 59, 1], ![35, -14, 70, 7],
          ![39, -42, 56, 1], ![30, -35, 60, 1], ![30, -54, 50, 2], ![31, -35, 60, 1],
          ![21, -40, 58, 1], ![20, -16, 68, 2], ![42, -42, 57, 3], ![33, -47, 54, 1],
          ![15, -27, 64, 1], ![18, -27, 64, 1], ![12, -10, 70, 2], ![30, -40, 58, 1],
          ![29, -44, 56, 1], ![84, 12, 60, 12], ![43, -40, 57, 1], ![28, -20, 66, 1],
          ![15, -25, 65, 1], ![21, -30, 63, 1], ![18, 2, 72, 2], ![21, -39, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -41, 58, 1], ![18, -34, 62, 2], ![26, -41, 58, 1], ![23, -35, 61, 1],
          ![45, -36, 60, 3], ![26, -50, 53, 1], ![24, -32, 64, 4], ![35, -48, 54, 1],
          ![31, -41, 58, 1], ![16, -30, 64, 2], ![36, -53, 51, 1], ![48, -48, 54, 3],
          ![41, -35, 60, 1], ![30, -47, 55, 1], ![34, -38, 60, 2], ![19, -29, 64, 1],
          ![41, -44, 56, 1], ![26, -30, 64, 2], ![36, -41, 58, 1], ![31, -49, 54, 1],
          ![35, -47, 55, 1], ![50, -48, 53, 1], ![60, -48, 54, 6], ![35, -27, 64, 1],
          ![43, -53, 51, 1], ![40, -40, 60, 4], ![36, -49, 54, 1], ![23, -27, 65, 1],
          ![39, -39, 59, 1], ![12, -9, 72, 3], ![22, -40, 60, 2], ![19, -37, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -49, 54, 1], ![38, -34, 62, 2], ![38, -27, 64, 1], ![23, -35, 62, 1],
          ![23, -45, 57, 1], ![20, -33, 63, 1], ![56, 56, 56, 56], ![29, -37, 61, 1],
          ![39, -60, 48, 3], ![36, -30, 64, 2], ![33, 0, 77, 11], ![45, -65, 43, 1],
          ![33, -45, 57, 1], ![44, -49, 54, 1], ![38, -54, 52, 2], ![36, -18, 72, 9],
          ![25, -40, 60, 1], ![26, -14, 70, 2], ![26, -38, 61, 1], ![33, -49, 55, 1],
          ![23, -29, 65, 1], ![92, -69, -23, 23], ![36, -36, 62, 2], ![51, -34, 68, 17],
          ![20, -32, 64, 1], ![44, -32, 64, 4], ![69, -36, 57, 3], ![28, -48, 56, 1],
          ![43, -55, 51, 1], ![33, -38, 61, 1], ![22, -38, 62, 2], ![35, -40, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -48, 56, 1], ![60, -60, 48, 6], ![20, -35, 63, 1], ![25, -45, 58, 1],
          ![39, 0, 78, 13], ![30, -43, 59, 1], ![52, -48, 56, 4], ![31, -20, 68, 1],
          ![31, -45, 58, 1], ![32, -38, 62, 2], ![38, -38, 61, 1], ![33, -52, 54, 1],
          ![54, -60, 48, 3], ![21, 0, 77, 7], ![22, -30, 66, 2], ![23, -42, 60, 1],
          ![25, -42, 60, 1], ![30, -50, 56, 2], ![26, -44, 59, 1], ![57, 57, 57, 57],
          ![19, -34, 64, 1], ![26, -36, 63, 1], ![12, -20, 70, 2], ![24, -34, 64, 1],
          ![43, -27, 65, 1], ![40, -40, 64, 8], ![26, -29, 66, 1], ![29, -53, 54, 1],
          ![39, -49, 56, 1], ![31, -36, 63, 1], ![54, -54, 54, 6], ![28, -50, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -37, 63, 1], ![26, -44, 60, 2], ![24, -37, 63, 1], ![33, -50, 56, 1],
          ![49, -53, 53, 1], ![30, -45, 60, 3], ![40, -52, 56, 4], ![49, -37, 61, 1],
          ![29, -47, 58, 1], ![28, -48, 58, 2], ![26, -14, 71, 1], ![38, -50, 56, 1],
          ![25, -25, 68, 1], ![34, -29, 66, 1], ![36, -44, 60, 2], ![23, -40, 62, 1],
          ![27, -45, 63, 9], ![12, -16, 72, 2], ![25, -38, 63, 1], ![28, -44, 60, 1],
          ![36, -54, 54, 1], ![18, -34, 65, 1], ![38, -48, 58, 2], ![39, -39, 63, 3],
          ![25, -48, 58, 1], ![20, -20, 72, 4], ![14, -27, 68, 1], ![33, -40, 62, 1],
          ![19, -27, 68, 1], ![38, -32, 65, 1], ![50, -50, 56, 2], ![34, -48, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -43, 61, 1], ![58, 58, 58, 58], ![42, -9, 72, 3], ![45, -60, 50, 1],
          ![25, -37, 64, 1], ![26, -24, 69, 1], ![32, -40, 64, 4], ![31, -45, 60, 1],
          ![35, -56, 56, 7], ![36, -66, 48, 6], ![38, -50, 57, 1], ![23, -33, 66, 1],
          ![33, -47, 59, 1], ![46, -36, 63, 1], ![50, -66, 46, 2], ![35, -47, 59, 1],
          ![25, -28, 68, 1], ![22, -18, 72, 2], ![26, -44, 61, 1], ![25, -38, 64, 1],
          ![15, -21, 72, 3], ![38, -47, 59, 1], ![68, -68, 42, 2], ![19, -34, 66, 1],
          ![21, -34, 66, 1], ![40, -48, 60, 4], ![30, -48, 59, 1], ![48, -72, 42, 3],
          ![41, -45, 60, 1], ![42, -54, 55, 1], ![16, -20, 72, 2], ![31, -50, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -41, 63, 1], ![26, -40, 64, 2], ![24, -39, 64, 1], ![23, -27, 69, 1],
          ![23, -37, 65, 1], ![36, -55, 55, 1], ![96, -72, -24, 24], ![29, -39, 64, 1],
          ![23, -35, 66, 1], ![28, -36, 66, 2], ![26, -49, 59, 1], ![29, -49, 59, 1],
          ![33, -47, 60, 1], ![30, -54, 57, 3], ![34, -48, 60, 2], ![49, -28, 70, 7],
          ![59, 59, 59, 59], ![36, -48, 60, 2], ![36, -41, 63, 1], ![30, -30, 68, 1],
          ![9, -17, 73, 1], ![29, -42, 63, 1], ![48, -26, 68, 2], ![35, -37, 65, 1],
          ![15, -24, 72, 3], ![44, -56, 56, 4], ![40, -47, 60, 1], ![44, -44, 66, 11],
          ![39, -34, 66, 1], ![34, -42, 63, 1], ![60, -64, 48, 2], ![15, -15, 75, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -27, 70, 1], ![50, -26, 68, 2], ![24, -43, 63, 1], ![23, -45, 62, 1],
          ![41, -39, 64, 1], ![28, -45, 62, 1], ![52, -40, 64, 4], ![34, -52, 58, 1],
          ![29, -47, 61, 1], ![20, -34, 68, 2], ![18, -33, 69, 3], ![91, 13, 65, 13],
          ![31, -29, 69, 1], ![34, -43, 63, 1], ![30, -50, 60, 2], ![33, -49, 60, 1],
          ![33, -39, 65, 1], ![54, -36, 72, 18], ![40, -57, 55, 1], ![25, -42, 64, 1],
          ![33, -23, 71, 1], ![26, -40, 65, 1], ![20, -30, 70, 2], ![34, -32, 68, 1],
          ![26, -38, 66, 1], ![64, -48, 64, 16], ![30, -40, 65, 1], ![17, -29, 70, 1],
          ![39, -51, 60, 3], ![46, -60, 53, 1], ![42, -46, 62, 2], ![31, -50, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -55, 57, 1], ![42, -50, 60, 2], ![18, -32, 69, 1], ![48, -60, 54, 3],
          ![25, -43, 64, 1], ![26, -45, 63, 1], ![44, -64, 52, 4], ![29, -43, 64, 1],
          ![38, -42, 64, 1], ![28, -48, 62, 2], ![42, -35, 70, 7], ![29, -39, 66, 1],
          ![21, -35, 68, 1], ![38, -52, 59, 1], ![42, -54, 60, 6], ![25, -35, 68, 1],
          ![35, -45, 63, 1], ![30, -36, 68, 2], ![36, -45, 63, 1], ![65, -32, 64, 1],
          ![39, -33, 68, 1], ![42, -57, 57, 3], ![38, -48, 62, 2], ![43, -42, 64, 1],
          ![29, -44, 64, 1], ![36, -28, 72, 4], ![30, -42, 65, 1], ![21, -36, 68, 1],
          ![29, -33, 69, 1], ![40, -43, 64, 1], ![38, -24, 72, 2], ![26, -36, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -21, 75, 3], ![18, -28, 72, 2], ![33, -50, 61, 1], ![28, -52, 60, 1],
          ![30, -52, 60, 1], ![26, -34, 69, 1], ![64, -56, 56, 4], ![45, -24, 72, 3],
          ![41, -39, 66, 1], ![38, -56, 58, 2], ![29, -54, 59, 1], ![25, -32, 70, 1],
          ![45, -33, 68, 1], ![18, -30, 71, 1], ![26, -50, 62, 2], ![13, -15, 76, 1],
          ![61, 61, 61, 61], ![42, 0, 84, 14], ![72, -45, 63, 9], ![36, -36, 68, 1],
          ![30, -32, 70, 1], ![34, -34, 69, 1], ![36, -50, 62, 2], ![24, -42, 66, 1],
          ![45, -63, 53, 1], ![36, 0, 84, 12], ![46, -60, 55, 1], ![29, -42, 66, 1],
          ![66, -44, 66, 11], ![30, -48, 63, 1], ![40, -60, 56, 2], ![28, -50, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -22, 74, 1], ![38, -38, 68, 2], ![34, -48, 63, 1], ![18, -34, 70, 1],
          ![57, -57, 57, 3], ![33, -30, 71, 1], ![24, -16, 80, 8], ![28, -22, 74, 1],
          ![23, -43, 66, 1], ![28, -44, 66, 2], ![19, -32, 71, 1], ![27, -39, 69, 3],
          ![32, -54, 60, 1], ![30, -47, 64, 1], ![46, -50, 62, 2], ![23, -37, 69, 1],
          ![21, -24, 74, 1], ![38, -58, 58, 2], ![33, -62, 55, 1], ![21, -35, 70, 1],
          ![35, -47, 64, 1], ![42, -44, 65, 1], ![36, -48, 66, 6], ![43, -50, 62, 1],
          ![55, -55, 58, 1], ![40, -32, 72, 4], ![38, -47, 64, 1], ![21, -40, 68, 1],
          ![40, -38, 68, 1], ![24, -15, 78, 3], ![68, -56, 56, 2], ![30, -48, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -35, 70, 1], ![62, 62, 62, 62], ![30, -50, 63, 1], ![26, -18, 76, 1],
          ![34, -48, 64, 1], ![29, -38, 69, 1], ![72, -40, 64, 4], ![41, -53, 61, 1],
          ![39, -9, 78, 3], ![56, -66, 52, 2], ![40, -55, 60, 1], ![23, -45, 66, 1],
          ![21, 0, 84, 7], ![28, -45, 66, 1], ![30, -46, 66, 2], ![21, -27, 75, 3],
          ![40, -48, 64, 1], ![26, -50, 64, 2], ![20, -37, 70, 1], ![23, -37, 70, 1],
          ![31, -41, 68, 1], ![36, -33, 71, 1], ![56, -50, 62, 2], ![43, -34, 70, 1],
          ![31, -39, 69, 1], ![40, -16, 80, 8], ![75, -54, 57, 3], ![44, -48, 64, 1],
          ![43, -37, 69, 1], ![38, -45, 66, 1], ![34, -38, 70, 2], ![39, -49, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, -38, 68, 1], ![36, -60, 60, 6], ![46, -50, 63, 1], ![59, -63, 54, 1],
          ![41, -49, 64, 1], ![50, -55, 60, 1], ![56, -12, 76, 4], ![35, -60, 58, 1],
          ![36, -60, 58, 1], ![28, -16, 78, 2], ![16, -23, 76, 1], ![39, -39, 69, 1],
          ![30, -36, 72, 3], ![16, -29, 74, 1], ![26, -44, 68, 2], ![25, -43, 68, 1],
          ![21, -29, 74, 1], ![30, -44, 68, 2], ![34, -59, 59, 1], ![63, 63, 63, 63],
          ![57, -38, 76, 19], ![40, -37, 70, 1], ![30, -40, 70, 2], ![33, -49, 65, 1],
          ![63, -69, 50, 1], ![40, -8, 80, 4], ![34, -43, 68, 1], ![29, -53, 63, 1],
          ![35, -43, 68, 1], ![36, -61, 58, 1], ![114, -48, 48, 6], ![55, -38, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -53, 63, 1], ![46, -58, 60, 2], ![25, -42, 69, 1], ![21, -40, 70, 1],
          ![26, -24, 76, 1], ![30, -30, 75, 3], ![44, -60, 60, 4], ![25, -33, 73, 1],
          ![33, -48, 66, 1], ![36, -56, 62, 2], ![26, -38, 71, 1], ![29, -24, 76, 1],
          ![31, -40, 70, 1], ![46, -61, 58, 1], ![36, -36, 72, 2], ![35, -52, 64, 1],
          ![57, -39, 69, 3], ![38, -24, 76, 2], ![68, -51, 68, 17], ![25, -43, 69, 1],
          ![38, -52, 64, 1], ![26, -49, 66, 1], ![104, -78, -26, 26], ![27, -39, 72, 3],
          ![31, -49, 66, 1], ![40, -28, 76, 4], ![26, -39, 71, 1], ![51, -61, 58, 1],
          ![23, -32, 74, 1], ![14, -27, 76, 1], ![40, -60, 60, 2], ![43, -52, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -43, 69, 1], ![38, -46, 68, 2], ![54, -54, 63, 3], ![28, -32, 74, 1],
          ![31, -55, 63, 1], ![26, -44, 69, 1], ![64, 64, 64, 64], ![35, -55, 63, 1],
          ![19, -33, 74, 1], ![36, -54, 66, 6], ![31, -44, 69, 1], ![30, -42, 70, 1],
          ![41, -45, 68, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Witnesses :
    Fin 52 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block051Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161_checked :
    ∀ b : Fin 52,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Block051_checked

/-- The checked finite certificate for representative 161. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative161_checked

/-- Escalation code for representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 4)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 1, 1], ![2, 0, 2, 2], ![3, 1, 3, 1], ![3, 0, 3, 3], ![5, -4, 2, 1],
          ![2, -3, 4, 1], ![4, 0, 4, 4], ![1, 0, 6, 1], ![6, -7, 1, 1], ![6, 2, 6, 2],
          ![2, -3, 6, 1], ![6, -5, 5, 1], ![3, -2, 7, 1], ![3, -3, 7, 1], ![6, 0, 6, 6],
          ![5, -4, 7, 1], ![8, -7, 5, 1], ![10, -8, 4, 2], ![6, -7, 6, 1], ![7, 0, 7, 7],
          ![7, -4, 8, 1], ![9, 3, 9, 3], ![4, -6, 8, 2], ![5, -9, 6, 1], ![3, -2, 10, 1],
          ![8, 0, 8, 8], ![8, 1, 10, 1], ![3, -4, 10, 1], ![6, -8, 8, 1], ![16, -7, 6, 1],
          ![2, 0, 12, 2], ![7, -9, 8, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 9, 9], ![12, -14, 2, 2], ![11, -15, 1, 1], ![6, -5, 11, 1], ![3, -3, 12, 1],
          ![6, -3, 12, 1], ![12, 4, 12, 4], ![15, -12, 6, 3], ![6, -7, 11, 1],
          ![4, -6, 12, 2], ![3, -3, 13, 1], ![6, -6, 12, 1], ![3, -4, 13, 1],
          ![9, 5, 13, 1], ![12, -10, 10, 2], ![11, -6, 12, 1], ![11, 0, 11, 11],
          ![6, -4, 14, 2], ![6, -9, 12, 3], ![10, -10, 11, 1], ![5, -9, 12, 1],
          ![7, 1, 15, 1], ![6, -6, 14, 2], ![6, -8, 13, 1], ![8, -8, 13, 1],
          ![12, 0, 12, 12], ![14, -15, 8, 1], ![8, -9, 13, 1], ![8, -4, 15, 1],
          ![18, -7, 12, 1], ![10, -8, 14, 2], ![9, -10, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -12, 12, 1], ![16, -14, 10, 2], ![5, -7, 15, 1], ![13, 0, 13, 13],
          ![3, 0, 18, 3], ![2, 13, 16, 1], ![20, -16, 8, 4], ![13, -13, 12, 1],
          ![10, -15, 11, 1], ![12, -14, 12, 2], ![6, -7, 16, 1], ![18, -21, 3, 3],
          ![7, 1, 18, 1], ![11, -3, 17, 1], ![14, 0, 14, 14], ![6, -6, 17, 1],
          ![8, -14, 13, 1], ![14, -8, 16, 2], ![5, -7, 17, 1], ![8, -7, 17, 1],
          ![11, -16, 12, 1], ![9, -15, 13, 1], ![18, 6, 18, 6], ![11, -10, 16, 1],
          ![2, -3, 19, 1], ![8, -12, 16, 4], ![7, -3, 19, 1], ![10, -9, 17, 1],
          ![15, -10, 16, 1], ![6, -9, 18, 3], ![10, -18, 12, 2], ![8, -14, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -12, 16, 1], ![6, -4, 20, 2], ![13, -23, 7, 1], ![0, 1, 21, 1],
          ![3, -4, 20, 1], ![11, -15, 15, 1], ![16, 0, 16, 16], ![9, -10, 18, 1],
          ![18, -15, 15, 3], ![16, 2, 20, 2], ![17, -3, 19, 1], ![8, -13, 17, 1],
          ![12, -8, 19, 1], ![10, -15, 16, 1], ![6, -8, 20, 2], ![9, -6, 21, 3],
          ![10, -17, 15, 1], ![12, -16, 16, 2], ![16, -15, 16, 1], ![17, 0, 17, 17],
          ![13, -7, 20, 1], ![21, 7, 21, 7], ![32, -14, 12, 2], ![13, -13, 18, 1],
          ![6, -7, 21, 1], ![4, 0, 24, 4], ![9, -9, 21, 3], ![10, -10, 20, 1],
          ![7, -8, 21, 1], ![13, -19, 15, 1], ![14, -18, 16, 2], ![9, -15, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -13, 19, 1], ![18, 0, 18, 18], ![14, -15, 18, 1], ![8, -12, 20, 1],
          ![6, -10, 21, 1], ![10, -19, 16, 1], ![24, -28, 4, 4], ![8, -8, 22, 1],
          ![11, -18, 17, 1], ![22, -30, 2, 2], ![13, -3, 23, 1], ![16, -18, 17, 1],
          ![15, -12, 21, 3], ![20, -19, 16, 1], ![12, -10, 22, 2], ![11, -12, 21, 1],
          ![19, 0, 19, 19], ![6, -6, 24, 2], ![18, -7, 22, 1], ![24, -21, 15, 3],
          ![11, -15, 20, 1], ![0, 5, 26, 1], ![12, -6, 24, 2], ![15, -15, 20, 1],
          ![8, -2, 25, 1], ![24, 8, 24, 8], ![0, 1, 26, 1], ![9, -10, 23, 1],
          ![12, -18, 19, 1], ![18, -19, 18, 1], ![30, -24, 12, 6], ![11, -13, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -20, 18, 1], ![12, -14, 22, 2], ![15, -15, 21, 1], ![16, -15, 21, 1],
          ![10, -14, 22, 1], ![18, -21, 18, 3], ![8, -12, 24, 4], ![5, -4, 26, 1],
          ![15, -14, 22, 1], ![6, -6, 26, 2], ![22, -23, 16, 1], ![12, -17, 21, 1],
          ![26, -12, 21, 1], ![12, -19, 20, 1], ![12, -12, 24, 2], ![8, -14, 23, 1],
          ![21, 0, 21, 21], ![6, -8, 26, 2], ![6, -7, 26, 1], ![18, -13, 23, 1],
          ![11, -20, 20, 1], ![9, -15, 23, 1], ![18, 10, 26, 2], ![21, -12, 24, 3],
          ![10, -19, 21, 1], ![24, -20, 20, 4], ![15, -19, 21, 1], ![6, -6, 27, 1],
          ![21, -16, 22, 1], ![16, -7, 26, 1], ![22, -12, 24, 2], ![6, -10, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -12, 25, 1], ![22, 0, 22, 22], ![27, 9, 27, 9], ![6, -8, 27, 1],
          ![8, -8, 27, 1], ![13, -7, 27, 1], ![12, -8, 28, 4], ![18, -12, 25, 1],
          ![8, -14, 25, 1], ![12, -18, 24, 6], ![25, -19, 21, 1], ![11, -12, 26, 1],
          ![12, -12, 26, 1], ![15, -27, 17, 1], ![20, -20, 22, 2], ![7, -13, 26, 1],
          ![12, -19, 23, 1], ![10, -18, 24, 2], ![15, -15, 25, 1], ![23, 0, 23, 23],
          ![15, -27, 18, 3], ![43, -23, 13, 1], ![14, 2, 30, 2], ![35, -28, 14, 7],
          ![10, -12, 27, 1], ![12, -12, 28, 4], ![12, 1, 30, 1], ![9, -6, 30, 3],
          ![11, -15, 26, 1], ![23, -19, 23, 1], ![12, -16, 26, 2], ![15, -15, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -10, 28, 1], ![16, -16, 26, 2], ![25, -7, 27, 1], ![10, -14, 27, 1],
          ![21, -28, 18, 1], ![18, -23, 22, 1], ![24, 0, 24, 24], ![15, -14, 27, 1],
          ![16, -25, 21, 1], ![28, -30, 16, 2], ![13, -19, 25, 1], ![15, -24, 22, 1],
          ![11, -13, 28, 1], ![24, 3, 30, 3], ![16, -18, 26, 2], ![20, -24, 22, 1],
          ![11, -16, 27, 1], ![16, -8, 30, 2], ![26, -23, 22, 1], ![13, -14, 28, 1],
          ![16, -16, 27, 1], ![21, -23, 23, 1], ![36, -14, 24, 2], ![9, -15, 28, 1],
          ![9, -12, 30, 3], ![20, -16, 28, 4], ![14, -15, 28, 1], ![12, -13, 29, 1],
          ![21, -16, 27, 1], ![21, -27, 21, 1], ![18, -20, 26, 2], ![18, -24, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -20, 26, 1], ![16, -24, 24, 2], ![30, -27, 20, 1], ![10, -12, 30, 1],
          ![18, -22, 25, 1], ![17, -7, 31, 1], ![32, -28, 20, 4], ![21, -20, 26, 1],
          ![10, -10, 31, 1], ![10, -14, 30, 2], ![48, -21, 18, 3], ![23, -22, 25, 1],
          ![11, -18, 28, 1], ![11, -3, 33, 1], ![26, 0, 26, 26], ![16, -18, 28, 1],
          ![12, -14, 30, 1], ![6, 0, 36, 6], ![14, -21, 28, 7], ![11, -12, 31, 1],
          ![13, -19, 28, 1], ![10, -15, 30, 1], ![4, 26, 32, 2], ![17, -19, 28, 1],
          ![20, -30, 21, 1], ![40, -32, 16, 8], ![16, -15, 30, 1], ![12, -20, 28, 1],
          ![21, -27, 24, 3], ![48, -23, 18, 1], ![26, -26, 24, 2], ![17, -18, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -24, 26, 1], ![20, -30, 22, 2], ![33, 11, 33, 11], ![27, 0, 27, 27],
          ![13, -17, 30, 1], ![13, -23, 27, 1], ![24, -28, 24, 4], ![9, -10, 33, 1],
          ![18, -23, 27, 1], ![12, -14, 32, 2], ![22, -35, 18, 1], ![25, -22, 27, 1],
          ![14, -10, 33, 1], ![15, -27, 25, 1], ![36, -42, 6, 6], ![21, -31, 22, 1],
          ![20, -27, 25, 1], ![14, 2, 36, 2], ![12, -19, 30, 1], ![12, -17, 31, 1],
          ![13, -23, 28, 1], ![33, -45, 3, 3], ![22, -6, 34, 2], ![21, -13, 32, 1],
          ![8, -13, 33, 1], ![28, 0, 28, 28], ![32, -19, 28, 1], ![15, -20, 30, 1],
          ![11, -16, 32, 1], ![22, -19, 30, 1], ![12, -12, 34, 2], ![18, -24, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -15, 33, 3], ![16, -28, 26, 2], ![15, -7, 35, 1], ![12, -23, 29, 1],
          ![13, -17, 32, 1], ![9, -15, 33, 1], ![28, -16, 32, 4], ![9, -9, 36, 3],
          ![14, -15, 33, 1], ![10, -14, 34, 2], ![15, -27, 27, 1], ![13, -18, 32, 1],
          ![16, -20, 31, 1], ![21, -35, 21, 1], ![16, -14, 34, 2], ![15, -29, 26, 1],
          ![29, 0, 29, 29], ![22, -32, 24, 2], ![18, -9, 36, 3], ![12, -8, 36, 1],
          ![15, -19, 32, 1], ![27, -23, 29, 1], ![18, -30, 26, 2], ![13, -12, 35, 1],
          ![30, -20, 30, 1], ![36, 12, 36, 12], ![20, -19, 32, 1], ![11, -18, 33, 1],
          ![13, -24, 30, 1], ![6, -3, 38, 1], ![22, -20, 32, 2], ![41, -31, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -29, 27, 1], ![4, -6, 38, 2], ![13, -7, 37, 1], ![12, -23, 31, 1],
          ![45, -36, 18, 9], ![17, -23, 31, 1], ![16, -24, 32, 8], ![11, -12, 36, 1],
          ![10, -15, 35, 1], ![14, -6, 38, 2], ![38, -23, 28, 1], ![18, -21, 33, 3],
          ![14, -20, 33, 1], ![27, -35, 23, 1], ![20, -18, 34, 2], ![17, -32, 26, 1],
          ![30, -29, 27, 1], ![30, -20, 32, 2], ![30, -19, 32, 1], ![10, -14, 36, 1],
          ![7, 0, 42, 7], ![16, -23, 32, 1], ![12, -18, 36, 6], ![15, -14, 36, 1],
          ![8, -12, 37, 1], ![20, -36, 24, 4], ![10, -15, 36, 1], ![13, -12, 37, 1],
          ![32, -22, 31, 1], ![9, -9, 39, 3], ![16, -28, 30, 2], ![23, -27, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 31, 31], ![24, -24, 32, 2], ![38, -47, 10, 1], ![26, -25, 31, 1],
          ![14, -10, 38, 1], ![13, -23, 33, 1], ![12, -8, 40, 4], ![21, -15, 36, 1],
          ![18, -18, 36, 3], ![26, -46, 14, 2], ![17, -27, 31, 1], ![18, -19, 35, 1],
          ![27, -13, 36, 1], ![21, -27, 31, 1], ![0, 2, 42, 2], ![9, -12, 39, 3],
          ![15, -20, 35, 1], ![6, -8, 40, 2], ![20, -35, 26, 1], ![28, -33, 27, 1],
          ![11, -16, 37, 1], ![39, 13, 39, 13], ![22, -30, 30, 2], ![21, -20, 35, 1],
          ![14, -25, 33, 1], ![32, 0, 32, 32], ![27, 15, 39, 3], ![42, -49, 7, 7],
          ![23, -33, 28, 1], ![20, -27, 32, 1], ![18, -20, 36, 2], ![9, -15, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -22, 35, 1], ![36, -30, 30, 6], ![14, -15, 38, 1], ![11, -18, 37, 1],
          ![13, -18, 37, 1], ![33, -39, 23, 1], ![32, 4, 40, 4], ![11, -10, 40, 1],
          ![21, -28, 32, 1], ![34, -6, 38, 2], ![28, -27, 32, 1], ![10, -19, 37, 1],
          ![33, -18, 36, 3], ![15, -19, 37, 1], ![16, -26, 34, 2], ![15, -29, 32, 1],
          ![25, -30, 31, 1], ![24, -16, 38, 2], ![22, -35, 28, 1], ![33, 0, 33, 33],
          ![16, -22, 36, 1], ![23, -39, 25, 1], ![20, -30, 32, 2], ![13, -18, 38, 1],
          ![28, -17, 37, 1], ![12, -16, 40, 4], ![43, -19, 33, 1], ![22, -22, 36, 1],
          ![18, -18, 38, 1], ![25, -19, 37, 1], ![18, -12, 42, 6], ![13, -19, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 35, 1], ![20, -34, 30, 2], ![33, -39, 25, 1], ![26, -22, 36, 1],
          ![33, -32, 30, 1], ![18, -27, 36, 9], ![24, -32, 32, 4], ![12, -20, 38, 1],
          ![14, -20, 38, 1], ![32, -30, 32, 2], ![22, -19, 38, 1], ![20, -22, 37, 1],
          ![17, -30, 33, 1], ![26, -31, 32, 1], ![34, 0, 34, 34], ![15, -25, 36, 1],
          ![30, -30, 33, 3], ![26, -14, 40, 2], ![20, -35, 30, 1], ![20, -27, 35, 1],
          ![21, -25, 36, 1], ![21, -23, 37, 1], ![42, 14, 42, 14], ![15, -27, 36, 3],
          ![15, -14, 41, 1], ![64, -28, 24, 4], ![25, -27, 35, 1], ![10, -15, 41, 1],
          ![13, -8, 43, 1], ![30, -35, 30, 1], ![26, -26, 36, 2], ![23, -33, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -15, 41, 1], ![12, -14, 42, 2], ![21, 3, 45, 3], ![20, -35, 31, 1],
          ![17, -27, 36, 1], ![18, -23, 38, 1], ![8, 0, 48, 8], ![13, -19, 40, 1],
          ![26, -35, 31, 1], ![18, -18, 42, 6], ![28, -7, 42, 1], ![12, -17, 41, 1],
          ![13, -24, 38, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Witnesses :
    Fin 16 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block015Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162_checked :
    ∀ b : Fin 16,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Block015_checked

/-- The checked finite certificate for representative 162. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative162_checked

/-- Escalation code for representative 163. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 5)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 163. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![4, -3, 1, 1], ![3, 0, 0, 3], ![3, -1, 4, 1],
          ![1, 0, 5, 1], ![4, 0, 0, 4], ![0, 2, 6, 1], ![3, 1, 6, 1], ![8, -6, 2, 2],
          ![0, 2, 7, 1], ![5, -5, 5, 1], ![3, -4, 6, 1], ![8, -9, 1, 1], ![6, 0, 0, 6],
          ![5, -7, 5, 1], ![2, -2, 8, 1], ![6, -2, 8, 2], ![1, 0, 9, 1], ![7, 0, 0, 7],
          ![6, -4, 8, 1], ![12, -9, 3, 3], ![2, 0, 10, 2], ![4, -6, 8, 1], ![7, -9, 6, 1],
          ![8, 0, 0, 8], ![6, -7, 8, 1], ![3, 1, 11, 1], ![3, -4, 10, 1], ![8, -6, 9, 1],
          ![0, 4, 12, 2], ![7, -1, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 163. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![6, 2, 12, 2], ![8, -8, 9, 1], ![5, -7, 10, 1], ![7, 0, 12, 1],
          ![4, -3, 12, 1], ![16, -12, 4, 4], ![9, -3, 12, 3], ![3, -1, 13, 1],
          ![0, 4, 14, 2], ![8, -9, 10, 1], ![1, 2, 14, 1], ![9, -11, 9, 1],
          ![4, -4, 13, 1], ![10, -10, 10, 2], ![7, -9, 11, 1], ![11, 0, 0, 11],
          ![6, -8, 12, 2], ![3, 0, 15, 3], ![9, -8, 12, 1], ![10, -8, 12, 1],
          ![6, -7, 13, 1], ![16, -18, 2, 2], ![15, -16, 6, 1], ![13, -12, 10, 1],
          ![12, 0, 0, 12], ![10, -5, 14, 1], ![9, -6, 14, 1], ![12, -10, 12, 1],
          ![8, -4, 15, 1], ![10, -14, 10, 2], ![6, -8, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 163. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -8, 14, 1], ![4, -4, 16, 2], ![14, -9, 13, 1], ![13, 0, 0, 13], ![0, 6, 18, 3],
          ![12, -14, 11, 1], ![12, -4, 16, 4], ![13, -11, 13, 1], ![5, -6, 16, 1],
          ![2, 0, 18, 2], ![12, -12, 13, 1], ![9, 3, 18, 3], ![9, -3, 17, 1],
          ![4, -5, 17, 1], ![14, 0, 0, 14], ![9, -15, 12, 1], ![9, -8, 16, 1],
          ![12, -8, 16, 2], ![11, -14, 13, 1], ![4, -4, 18, 1], ![7, -7, 17, 1],
          ![15, -10, 15, 1], ![24, -18, 6, 6], ![11, -7, 17, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 163. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Block002_checked

/-- The checked finite certificate for representative 163. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative163_checked

/-- Escalation code for representative 164. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 6)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 164. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![4, 1, 2, 1], ![3, 0, 0, 3], ![1, -1, 4, 1],
          ![7, -1, 3, 1], ![4, 0, 0, 4], ![3, -4, 4, 1], ![5, -2, 5, 1], ![8, 2, 4, 2],
          ![10, -7, 0, 1], ![1, 0, 7, 1], ![2, -1, 7, 1], ![6, -7, 4, 1], ![6, 0, 0, 6],
          ![3, 0, 8, 1], ![4, -4, 7, 1], ![2, -2, 8, 2], ![2, -3, 8, 1], ![7, 0, 0, 7],
          ![5, -6, 7, 1], ![12, 3, 6, 3], ![14, -2, 6, 2], ![1, 0, 10, 1], ![3, -4, 9, 1],
          ![8, 0, 0, 8], ![3, -5, 9, 1], ![10, -6, 8, 1], ![6, -9, 7, 1], ![1, -1, 11, 1],
          ![6, -8, 8, 2], ![5, -5, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 164. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![10, -4, 10, 2], ![4, 1, 12, 1], ![5, 0, 12, 1], ![5, -7, 10, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 164. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Witnesses :
    Fin 2 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block001Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164_checked :
    ∀ b : Fin 2,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Block001_checked

/-- The checked finite certificate for representative 164. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative164_checked

/-- Escalation code for representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![0, 1, 3, 1], ![3, 0, 0, 3], ![3, -4, 2, 1],
          ![8, -1, 2, 1], ![4, 0, 0, 4], ![4, -6, 2, 1], ![5, -4, 4, 1], ![0, 2, 6, 2],
          ![3, -4, 5, 1], ![5, -6, 4, 1], ![5, -5, 5, 1], ![4, -7, 4, 1], ![6, 0, 0, 6],
          ![9, -7, 4, 1], ![5, -7, 5, 1], ![6, -8, 4, 2], ![7, -4, 7, 1], ![7, 0, 0, 7],
          ![15, -4, 4, 1], ![0, 3, 9, 3], ![16, -2, 4, 2], ![7, -1, 9, 1], ![1, 0, 10, 1],
          ![8, 0, 0, 8], ![7, -8, 7, 1], ![5, -2, 10, 1], ![7, -5, 9, 1], ![5, -6, 9, 1],
          ![8, -12, 4, 2], ![7, -4, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![10, -8, 8, 2], ![2, 1, 12, 1], ![8, -12, 6, 1], ![3, -1, 12, 1],
          ![4, -5, 11, 1], ![0, 4, 12, 4], ![9, -12, 6, 3], ![9, -5, 11, 1],
          ![6, -8, 10, 2], ![9, -10, 9, 1], ![7, -9, 10, 1], ![13, -17, 1, 1],
          ![10, -7, 11, 1], ![10, -12, 8, 2], ![8, -6, 12, 1], ![11, 0, 0, 11],
          ![10, -10, 10, 2], ![24, -3, 6, 3], ![7, -1, 14, 1], ![7, -8, 12, 1],
          ![9, -10, 11, 1], ![8, -14, 8, 2], ![7, -9, 12, 1], ![12, -8, 12, 1],
          ![12, 0, 0, 12], ![10, -14, 9, 1], ![5, -6, 14, 1], ![7, -6, 14, 1],
          ![3, -4, 15, 1], ![18, -14, 8, 2], ![9, -11, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -5, 15, 1], ![10, -14, 10, 2], ![15, -12, 11, 1], ![13, 0, 0, 13],
          ![12, -18, 6, 3], ![20, -19, 4, 1], ![12, -16, 8, 4], ![7, -13, 12, 1],
          ![15, -15, 10, 1], ![14, -8, 14, 2], ![18, -11, 12, 1], ![15, -12, 12, 3],
          ![8, -14, 12, 1], ![8, -9, 15, 1], ![14, 0, 0, 14], ![17, -13, 12, 1],
          ![13, -17, 10, 1], ![30, -8, 8, 2], ![10, -10, 15, 1], ![15, -11, 14, 1],
          ![13, -7, 16, 1], ![9, -6, 17, 1], ![0, 6, 18, 6], ![15, -7, 16, 1],
          ![9, -7, 17, 1], ![32, -4, 8, 4], ![7, -8, 17, 1], ![10, -14, 14, 1],
          ![12, -10, 16, 1], ![9, -12, 15, 3], ![14, -2, 18, 2], ![15, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -15, 14, 1], ![2, 0, 20, 2], ![4, -5, 19, 1], ![7, -5, 19, 1], ![3, -2, 20, 1],
          ![5, -6, 19, 1], ![16, 0, 0, 16], ![15, -12, 16, 1], ![15, -18, 12, 3],
          ![14, -16, 14, 2], ![17, -14, 15, 1], ![9, -17, 14, 1], ![5, -5, 20, 1],
          ![14, -17, 14, 1], ![10, -4, 20, 2], ![15, -15, 15, 3], ![5, -9, 19, 1],
          ![14, -10, 18, 2], ![12, -15, 16, 1], ![17, 0, 0, 17], ![22, -16, 14, 1],
          ![0, 7, 21, 7], ![10, -12, 18, 2], ![7, -5, 21, 1], ![13, -16, 16, 1],
          ![16, -24, 8, 4], ![12, -21, 12, 3], ![9, -1, 22, 1], ![15, -7, 20, 1],
          ![18, -14, 17, 1], ![14, -8, 20, 2], ![15, -17, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 20, 1], ![18, 0, 0, 18], ![14, -16, 17, 1], ![13, -7, 21, 1],
          ![4, -6, 22, 1], ![12, -21, 14, 1], ![20, -16, 16, 4], ![16, -10, 20, 1],
          ![8, -12, 20, 1], ![4, 2, 24, 2], ![9, -10, 21, 1], ![13, -12, 20, 1],
          ![27, -21, 12, 3], ![10, -4, 23, 1], ![16, -24, 12, 2], ![4, -2, 24, 1],
          ![19, 0, 0, 19], ![6, -2, 24, 2], ![22, -25, 11, 1], ![15, -21, 15, 3],
          ![12, -14, 20, 1], ![13, -22, 15, 1], ![8, -10, 22, 2], ![13, -21, 16, 1],
          ![17, -8, 22, 1], ![0, 8, 24, 8], ![26, -20, 15, 1], ![5, -9, 23, 1],
          ![15, -15, 20, 1], ![10, -9, 23, 1], ![18, -24, 12, 6], ![15, -22, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -19, 17, 1], ![18, -10, 22, 2], ![7, -4, 25, 1], ![7, -13, 22, 1],
          ![5, -5, 25, 1], ![21, -12, 21, 3], ![12, -16, 20, 4], ![5, -9, 24, 1],
          ![5, -2, 26, 1], ![18, -20, 18, 2], ![22, -25, 14, 1], ![13, -14, 22, 1],
          ![7, -10, 24, 1], ![16, -25, 15, 1], ![14, -18, 20, 2], ![12, -10, 24, 1],
          ![21, 0, 0, 21], ![26, -34, 2, 2], ![12, -19, 20, 1], ![9, -5, 26, 1],
          ![7, -9, 25, 1], ![10, -14, 23, 1], ![20, -14, 22, 2], ![45, -12, 12, 3],
          ![5, -7, 26, 1], ![20, -24, 16, 4], ![10, -10, 25, 1], ![9, -17, 22, 1],
          ![18, -16, 22, 1], ![14, -17, 22, 1], ![16, -12, 24, 2], ![17, -9, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -20, 20, 1], ![22, 0, 0, 22], ![0, 9, 27, 9], ![19, -17, 22, 1],
          ![25, -17, 21, 1], ![14, -20, 21, 1], ![20, -20, 20, 4], ![9, -15, 24, 1],
          ![13, -22, 20, 1], ![48, -6, 12, 6], ![14, -15, 24, 1], ![9, -11, 26, 1],
          ![13, -21, 21, 1], ![15, -24, 19, 1], ![14, -2, 28, 2], ![7, -1, 29, 1],
          ![8, -12, 26, 1], ![14, -16, 24, 2], ![12, -9, 27, 1], ![23, 0, 0, 23],
          ![21, -3, 27, 3], ![10, -19, 23, 1], ![18, -20, 22, 2], ![21, -28, 14, 7],
          ![13, -21, 22, 1], ![16, -28, 16, 4], ![10, -4, 29, 1], ![3, 0, 30, 3],
          ![5, -9, 28, 1], ![14, -11, 27, 1], ![14, -18, 24, 2], ![22, -24, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -22, 22, 1], ![24, -16, 24, 2], ![10, -19, 24, 1], ![7, -13, 27, 1],
          ![15, -19, 24, 1], ![12, -13, 27, 1], ![24, 0, 0, 24], ![25, -19, 23, 1],
          ![9, -16, 26, 1], ![20, -28, 18, 2], ![20, -19, 24, 1], ![17, -13, 27, 1],
          ![24, -22, 22, 1], ![21, -24, 21, 3], ![10, -12, 28, 2], ![19, -20, 24, 1],
          ![13, -19, 25, 1], ![14, -12, 28, 2], ![18, -14, 27, 1], ![17, -19, 25, 1],
          ![17, -21, 24, 1], ![18, -17, 26, 1], ![6, -8, 30, 2], ![22, -24, 22, 1],
          ![15, -6, 30, 3], ![36, -28, 16, 4], ![8, -9, 30, 1], ![15, -11, 29, 1],
          ![15, -14, 28, 1], ![15, -24, 23, 1], ![18, -22, 24, 2], ![21, -15, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 30, 1], ![10, -10, 30, 2], ![10, -7, 31, 1], ![18, -26, 22, 1],
          ![19, -26, 22, 1], ![22, -10, 29, 1], ![20, -28, 20, 4], ![16, -10, 30, 1],
          ![17, -20, 26, 1], ![30, -24, 22, 2], ![15, -18, 27, 3], ![13, -4, 32, 1],
          ![13, -19, 27, 1], ![14, -21, 26, 1], ![26, 0, 0, 26], ![17, -19, 27, 1],
          ![25, -14, 28, 1], ![24, -36, 12, 6], ![56, -7, 14, 7], ![17, -15, 29, 1],
          ![9, -11, 31, 1], ![25, -22, 25, 1], ![40, -38, 8, 2], ![12, -14, 30, 1],
          ![13, -14, 30, 1], ![24, -32, 16, 8], ![10, -19, 28, 1], ![13, -21, 27, 1],
          ![21, -12, 30, 3], ![30, -31, 19, 1], ![14, -26, 24, 2], ![20, -26, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -15, 30, 1], ![30, -30, 20, 2], ![0, 11, 33, 11], ![27, 0, 0, 27],
          ![9, -11, 32, 1], ![14, -27, 24, 1], ![28, -16, 28, 4], ![19, -27, 24, 1],
          ![7, -5, 34, 1], ![36, -22, 24, 2], ![10, -17, 30, 1], ![13, -17, 30, 1],
          ![9, -15, 31, 1], ![12, -15, 31, 1], ![30, -24, 24, 6], ![7, -13, 32, 1],
          ![17, -25, 26, 1], ![16, -28, 24, 2], ![14, -20, 29, 1], ![15, -27, 25, 1],
          ![27, -14, 30, 1], ![6, 3, 36, 3], ![16, -18, 30, 2], ![12, -14, 32, 1],
          ![14, -26, 26, 1], ![28, 0, 0, 28], ![10, -17, 31, 1], ![13, -17, 31, 1],
          ![17, -21, 29, 1], ![23, -24, 27, 1], ![34, -26, 24, 2], ![7, -10, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 18, 3], ![26, -34, 20, 2], ![14, -22, 29, 1], ![9, -16, 32, 1],
          ![15, -24, 28, 1], ![27, -24, 27, 1], ![60, -16, 16, 4], ![9, -3, 36, 3],
          ![20, -24, 28, 1], ![20, -20, 30, 2], ![22, -33, 22, 1], ![9, -12, 34, 1],
          ![19, -16, 32, 1], ![30, -17, 30, 1], ![30, -22, 28, 2], ![14, -12, 34, 1],
          ![29, 0, 0, 29], ![26, -14, 32, 2], ![12, -15, 33, 3], ![18, -34, 22, 1],
          ![23, -16, 32, 1], ![10, -7, 36, 1], ![18, -12, 34, 2], ![20, -22, 30, 1],
          ![10, -14, 34, 1], ![0, 12, 36, 12], ![12, -19, 32, 1], ![29, -35, 21, 1],
          ![15, -14, 34, 1], ![18, -21, 31, 1], ![30, -14, 32, 2], ![19, -25, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -30, 26, 1], ![18, -14, 34, 2], ![13, -22, 31, 1], ![13, -24, 30, 1],
          ![27, -36, 18, 9], ![18, -22, 31, 1], ![64, -8, 16, 8], ![23, -19, 32, 1],
          ![19, -15, 34, 1], ![14, -16, 34, 2], ![7, -8, 37, 1], ![27, -15, 33, 3],
          ![23, -24, 30, 1], ![16, -25, 30, 1], ![20, -28, 28, 2], ![19, -21, 32, 1],
          ![20, -16, 34, 1], ![24, -20, 32, 2], ![18, -14, 35, 1], ![14, -22, 32, 1],
          ![28, -42, 14, 7], ![16, -15, 35, 1], ![18, -24, 30, 6], ![19, -22, 32, 1],
          ![25, -25, 30, 1], ![28, -4, 36, 4], ![18, -31, 27, 1], ![9, -11, 37, 1],
          ![25, -29, 28, 1], ![27, -30, 27, 3], ![30, -28, 28, 2], ![24, -22, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![18, -30, 28, 2], ![24, -11, 36, 1], ![9, -5, 39, 1],
          ![15, -29, 29, 1], ![14, -15, 36, 1], ![4, 0, 40, 4], ![18, -24, 32, 1],
          ![21, -27, 30, 3], ![8, -10, 38, 2], ![4, -7, 39, 1], ![13, -16, 36, 1],
          ![14, -16, 36, 1], ![12, -21, 34, 1], ![14, -10, 38, 2], ![39, -51, 3, 3],
          ![17, -21, 34, 1], ![6, -4, 40, 2], ![18, -27, 31, 1], ![24, -20, 34, 1],
          ![15, -17, 36, 1], ![0, 13, 39, 13], ![10, -12, 38, 2], ![23, -27, 31, 1],
          ![14, -26, 32, 1], ![32, 0, 0, 32], ![30, -21, 33, 3], ![35, -28, 28, 7],
          ![23, -19, 35, 1], ![22, -34, 27, 1], ![30, -24, 32, 2], ![16, -30, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -31, 29, 1], ![30, -36, 24, 6], ![14, -27, 32, 1], ![27, -31, 29, 1],
          ![9, -17, 37, 1], ![19, -32, 29, 1], ![28, -32, 28, 4], ![15, -11, 39, 1],
          ![26, -30, 30, 1], ![34, -28, 30, 2], ![24, -27, 32, 1], ![29, -26, 32, 1],
          ![24, -18, 36, 3], ![23, -16, 37, 1], ![18, -34, 28, 2], ![19, -20, 36, 1],
          ![10, -10, 40, 1], ![10, -10, 40, 2], ![14, -25, 34, 1], ![33, 0, 0, 33],
          ![22, -20, 36, 1], ![10, -14, 39, 1], ![28, -34, 28, 2], ![17, -29, 32, 1],
          ![17, -19, 37, 1], ![20, -8, 40, 4], ![30, -37, 26, 1], ![13, -22, 36, 1],
          ![15, -26, 34, 1], ![18, -24, 35, 1], ![30, -30, 30, 6], ![20, -26, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -32, 30, 1], ![10, -18, 38, 2], ![22, -24, 35, 1], ![9, -6, 42, 1],
          ![30, -32, 30, 1], ![72, -9, 18, 9], ![28, -20, 36, 4], ![25, -41, 24, 1],
          ![19, -27, 34, 1], ![24, -30, 32, 2], ![23, -32, 31, 1], ![9, -17, 39, 1],
          ![29, -21, 36, 1], ![18, -31, 32, 1], ![34, 0, 0, 34], ![23, -34, 30, 1],
          ![21, -3, 42, 3], ![44, -32, 28, 2], ![24, -31, 32, 1], ![19, -17, 39, 1],
          ![15, -15, 40, 1], ![16, -15, 40, 1], ![0, 14, 42, 14], ![21, -24, 36, 3],
          ![29, -27, 34, 1], ![20, -24, 36, 4], ![18, -27, 35, 1], ![15, -29, 34, 1],
          ![23, -14, 40, 1], ![20, -29, 34, 1], ![14, -10, 42, 2], ![23, -27, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -34, 30, 1], ![26, -32, 32, 2], ![27, -30, 33, 3], ![18, -26, 36, 1],
          ![19, -26, 36, 1], ![14, -20, 39, 1], ![32, -48, 16, 8], ![19, -30, 34, 1],
          ![37, -26, 34, 1], ![24, -42, 24, 6], ![19, -20, 39, 1], ![7, -13, 42, 1],
          ![15, -27, 36, 1], ![12, -21, 39, 1], ![18, -2, 44, 2], ![23, -17, 40, 1],
          ![17, -21, 39, 1], ![30, -14, 40, 2], ![22, -29, 35, 1], ![23, -29, 35, 1],
          ![21, -27, 36, 3], ![14, -26, 37, 1], ![36, -28, 34, 2], ![15, -17, 41, 1],
          ![25, -31, 34, 1], ![28, -16, 40, 4], ![27, -20, 39, 1], ![36, -24, 36, 3],
          ![32, -30, 34, 1], ![21, -28, 35, 7], ![30, -34, 32, 2], ![27, -45, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -20, 40, 1], ![20, -20, 40, 2], ![26, -30, 35, 1], ![13, -16, 42, 1],
          ![14, -16, 42, 1], ![32, -29, 35, 1], ![36, 0, 0, 36], ![27, -19, 40, 1],
          ![33, -29, 35, 1], ![28, -32, 34, 2], ![15, -24, 39, 1], ![13, -22, 40, 1],
          ![15, -22, 40, 1], ![30, -42, 27, 3], ![26, -14, 42, 2], ![15, -11, 44, 1],
          ![22, -30, 36, 1], ![8, -12, 44, 2], ![4, -5, 46, 1], ![33, -37, 31, 1],
          ![33, -44, 22, 11], ![38, -36, 31, 1], ![24, -42, 28, 2], ![13, -21, 41, 1],
          ![15, -18, 42, 3], ![40, -32, 32, 8], ![22, -25, 39, 1], ![13, -19, 42, 1],
          ![23, -31, 36, 1], ![24, -31, 36, 1], ![32, -20, 40, 2], ![21, -18, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -24, 40, 1], ![16, -24, 40, 2], ![30, -24, 39, 1], ![37, 0, 0, 37],
          ![18, -32, 36, 1], ![38, -26, 37, 1], ![8, 4, 48, 4], ![23, -32, 36, 1],
          ![27, -35, 34, 1], ![18, -20, 42, 2], ![9, -12, 45, 3], ![29, -35, 34, 1],
          ![17, -15, 44, 1], ![14, -21, 42, 1], ![26, -24, 40, 2], ![22, -36, 34, 1],
          ![23, -31, 37, 1], ![54, -42, 24, 6], ![34, -31, 36, 1], ![17, -16, 44, 1],
          ![25, -25, 40, 1], ![20, -35, 35, 1], ![20, -8, 46, 2], ![35, -22, 40, 1],
          ![35, -42, 28, 7], ![32, -48, 24, 4], ![26, -35, 35, 1], ![19, -37, 34, 1],
          ![27, -33, 36, 3], ![24, -37, 34, 1], ![8, -4, 48, 2], ![17, -25, 41, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -15, 45, 1], ![38, 0, 0, 38], ![42, -19, 40, 1], ![15, -15, 45, 3],
          ![17, -33, 37, 1], ![22, -14, 45, 1], ![12, -4, 48, 4], ![25, -27, 40, 1],
          ![40, -44, 28, 1], ![44, -50, 22, 2], ![17, -30, 39, 1], ![17, -24, 42, 1],
          ![18, -24, 42, 1], ![22, -30, 39, 1], ![30, -42, 30, 6], ![15, -17, 45, 1],
          ![12, -20, 44, 1], ![24, -28, 40, 2], ![22, -34, 37, 1], ![15, -27, 41, 1],
          ![17, -29, 40, 1], ![45, -36, 33, 3], ![26, -44, 30, 2], ![23, -36, 36, 1],
          ![24, -36, 36, 1], ![16, -20, 44, 4], ![26, -50, 25, 1], ![9, -16, 46, 1],
          ![17, -21, 44, 1], ![12, -13, 47, 1], ![26, -42, 32, 2], ![35, -35, 35, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 0, 39], ![34, -16, 44, 2], ![19, -32, 39, 1], ![14, -22, 44, 1],
          ![23, -37, 36, 1], ![30, -31, 39, 1], ![0, 16, 48, 16], ![36, -54, 18, 9],
          ![26, -30, 40, 1], ![52, -40, 30, 2], ![19, -36, 37, 1], ![19, -27, 42, 1],
          ![23, -16, 46, 1], ![20, -17, 46, 1], ![10, -18, 46, 2], ![24, -22, 44, 1],
          ![30, -30, 40, 1], ![30, -30, 40, 2], ![60, -57, 12, 3], ![25, -41, 34, 1],
          ![38, -36, 36, 1], ![17, -30, 41, 1], ![20, -18, 46, 2], ![18, -32, 40, 1],
          ![20, -32, 40, 1], ![36, -48, 24, 12], ![13, -22, 45, 1], ![20, -24, 44, 1],
          ![34, -20, 44, 1], ![18, -22, 45, 1], ![30, -44, 32, 2], ![14, -20, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -29, 42, 1], ![46, -38, 34, 2], ![42, -30, 39, 1], ![25, -24, 44, 1],
          ![21, -39, 36, 3], ![22, -38, 37, 1], ![36, -20, 44, 4], ![19, -35, 39, 1],
          ![13, -21, 46, 1], ![14, -8, 50, 2], ![24, -35, 39, 1], ![45, -45, 30, 3],
          ![15, -26, 44, 1], ![18, -32, 41, 1], ![14, -26, 44, 2], ![20, -26, 44, 1],
          ![18, -34, 40, 1], ![10, -10, 50, 2], ![18, -19, 47, 1], ![23, -39, 37, 1],
          ![27, -20, 46, 1], ![22, -36, 39, 1], ![42, -24, 42, 6], ![20, -22, 46, 1],
          ![19, -31, 42, 1], ![24, -32, 40, 8], ![28, -49, 28, 7], ![23, -31, 42, 1],
          ![23, -22, 46, 1], ![54, -33, 36, 3], ![10, -18, 48, 2], ![29, -41, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 0, 41], ![10, -4, 52, 2], ![26, -35, 40, 1], ![33, -34, 40, 1],
          ![19, -32, 42, 1], ![88, -11, 22, 11], ![36, -40, 36, 4], ![15, -19, 48, 1],
          ![45, -36, 36, 9], ![44, -50, 28, 2], ![14, -22, 47, 1], ![23, -21, 47, 1],
          ![9, -17, 49, 1], ![20, -19, 48, 1], ![26, -28, 44, 2], ![24, -42, 36, 3],
          ![17, -33, 42, 1], ![14, -20, 48, 2], ![22, -33, 42, 1], ![19, -35, 41, 1],
          ![29, -41, 37, 1], ![0, 17, 51, 17], ![32, -50, 30, 2], ![25, -19, 48, 1],
          ![27, -33, 42, 1], ![28, -36, 40, 4], ![24, -27, 45, 3], ![14, -26, 46, 1],
          ![34, -32, 42, 1], ![20, -39, 39, 1], ![24, -20, 48, 2], ![23, -34, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -19, 49, 1], ![42, 0, 0, 42], ![23, -36, 41, 1], ![39, -17, 47, 1],
          ![27, -34, 42, 1], ![22, -24, 47, 1], ![52, -68, 4, 4], ![33, -37, 40, 1],
          ![29, -30, 44, 1], ![24, -38, 40, 2], ![34, -42, 37, 1], ![33, -27, 45, 1],
          ![51, -39, 36, 3], ![19, -20, 49, 1], ![18, -10, 52, 2], ![23, -37, 41, 1],
          ![25, -27, 46, 1], ![14, -18, 50, 2], ![22, -20, 49, 1], ![39, -51, 30, 3],
          ![23, -39, 40, 1], ![18, -26, 47, 1], ![20, -28, 46, 2], ![19, -36, 42, 1],
          ![13, -19, 50, 1], ![40, -28, 44, 4], ![26, -30, 45, 1], ![20, -24, 48, 1],
          ![19, -12, 52, 1], ![27, -44, 37, 1], ![90, -24, 24, 6], ![33, -29, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -36, 42, 1], ![10, -14, 52, 2], ![30, -30, 45, 1], ![43, 0, 0, 43],
          ![26, -40, 40, 1], ![30, -30, 45, 3], ![40, -48, 32, 8], ![39, -52, 26, 13],
          ![20, -20, 50, 1], ![20, -20, 50, 2], ![18, -32, 45, 1], ![38, -26, 46, 1],
          ![20, -34, 44, 1], ![23, -32, 45, 1], ![18, -34, 44, 2], ![24, -30, 46, 1],
          ![45, -33, 42, 3], ![36, -32, 44, 2], ![33, -26, 47, 1], ![22, -38, 42, 1],
          ![27, -30, 46, 1], ![34, -42, 39, 1], ![28, -34, 44, 2], ![39, -21, 48, 3],
          ![18, -22, 50, 1], ![32, -24, 48, 4], ![22, -35, 44, 1], ![23, -29, 47, 1],
          ![63, -49, 28, 7], ![29, -46, 37, 1], ![34, -18, 50, 2], ![27, -35, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -42, 40, 1], ![40, -40, 40, 2], ![27, -18, 51, 3], ![20, -32, 46, 1],
          ![35, -34, 44, 1], ![22, -34, 45, 1], ![44, 0, 0, 44], ![22, -36, 44, 1],
          ![25, -32, 46, 1], ![0, 18, 54, 18], ![8, -9, 55, 1], ![17, -24, 50, 1],
          ![18, -24, 50, 1], ![34, -35, 44, 1], ![38, -34, 44, 2], ![15, -29, 48, 1],
          ![23, -21, 51, 1], ![50, -34, 42, 2], ![18, -22, 51, 1], ![19, -27, 49, 1],
          ![45, -21, 48, 3], ![16, -25, 50, 1], ![28, -40, 42, 2], ![25, -29, 48, 1],
          ![33, -32, 46, 1], ![40, -40, 40, 8], ![28, -31, 47, 1], ![27, -21, 51, 3],
          ![29, -37, 44, 1], ![25, -22, 51, 1], ![18, -30, 48, 2], ![13, -21, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -25, 50, 1], ![26, -44, 40, 2], ![28, -41, 42, 1], ![35, -49, 35, 7],
          ![19, -21, 52, 1], ![38, -34, 45, 1], ![96, -12, 24, 12], ![38, -32, 46, 1],
          ![17, -33, 47, 1], ![28, -30, 48, 2], ![22, -33, 47, 1], ![15, -27, 50, 1],
          ![27, -49, 37, 1], ![21, -24, 51, 3], ![18, -22, 52, 2], ![25, -37, 45, 1],
          ![17, -25, 51, 1], ![26, -42, 42, 2], ![13, -14, 55, 1], ![29, -35, 46, 1],
          ![39, -37, 44, 1], ![18, -34, 47, 1], ![30, -48, 38, 2], ![19, -36, 46, 1],
          ![30, -42, 42, 3], ![28, -4, 56, 4], ![14, -26, 51, 1], ![35, -25, 50, 1],
          ![33, -37, 45, 1], ![16, -15, 55, 1], ![14, -2, 58, 2], ![36, -30, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 44, 1], ![16, -24, 52, 2], ![42, -46, 39, 1], ![17, -29, 50, 1],
          ![43, -22, 50, 1], ![20, -37, 46, 1], ![28, -32, 48, 4], ![23, -24, 52, 1],
          ![25, -37, 46, 1], ![24, -18, 54, 2], ![27, -36, 45, 9], ![27, -31, 49, 1],
          ![23, -27, 51, 1], ![29, -26, 51, 1], ![46, 0, 0, 46], ![16, -30, 50, 1],
          ![9, -11, 57, 1], ![42, -6, 54, 6], ![23, -36, 47, 1], ![25, -34, 48, 1],
          ![9, -15, 56, 1], ![12, -21, 54, 1], ![20, -38, 46, 2], ![19, -26, 52, 1],
          ![26, -30, 50, 1], ![36, -40, 44, 4], ![15, -24, 53, 1], ![30, -34, 48, 1],
          ![45, -42, 42, 3], ![12, -19, 55, 1], ![42, -56, 28, 14], ![14, -16, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -22, 54, 1], ![26, -42, 44, 2], ![0, 19, 57, 19], ![27, -45, 42, 3],
          ![19, -22, 54, 1], ![38, -46, 41, 1], ![32, -56, 32, 8], ![35, -34, 48, 1],
          ![29, -26, 52, 1], ![20, -8, 58, 2], ![17, -30, 51, 1], ![33, -47, 41, 1],
          ![23, -32, 50, 1], ![22, -38, 47, 1], ![6, 0, 60, 6], ![27, -49, 40, 1],
          ![24, -16, 56, 1], ![10, -18, 56, 2], ![30, -24, 53, 1], ![47, 0, 0, 47],
          ![27, -40, 46, 1], ![12, -15, 57, 3], ![28, -22, 54, 2], ![19, -31, 51, 1],
          ![29, -22, 54, 1], ![28, -36, 48, 4], ![26, -20, 55, 1], ![32, -40, 46, 1],
          ![23, -39, 47, 1], ![32, -51, 39, 1], ![44, -48, 40, 2], ![27, -39, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -15, 57, 3], ![28, -44, 44, 2], ![28, -31, 51, 1], ![18, -34, 50, 1],
          ![27, -29, 52, 1], ![49, -28, 49, 7], ![48, -32, 48, 4], ![9, -6, 60, 3],
          ![34, -22, 54, 1], ![20, -38, 48, 2], ![27, -36, 49, 1], ![33, -41, 46, 1],
          ![15, -26, 54, 1], ![34, -41, 46, 1], ![14, -26, 54, 2], ![23, -42, 46, 1],
          ![25, -42, 46, 1], ![30, -38, 48, 2], ![15, -18, 57, 3], ![37, -35, 49, 1],
          ![15, -29, 53, 1], ![20, -39, 48, 1], ![24, -26, 54, 2], ![44, -66, 22, 11],
          ![13, -22, 56, 1], ![48, 0, 0, 48], ![24, -41, 47, 1], ![18, -22, 56, 1],
          ![25, -29, 53, 1], ![16, -25, 55, 1], ![50, -38, 46, 2], ![19, -32, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -46, 44, 1], ![18, -32, 52, 2], ![27, -24, 55, 1], ![24, -32, 52, 1],
          ![45, -36, 48, 3], ![45, -34, 49, 1], ![40, -56, 36, 4], ![35, -39, 48, 1],
          ![25, -25, 55, 1], ![40, -38, 48, 2], ![26, -25, 55, 1], ![45, -54, 36, 9],
          ![17, -33, 52, 1], ![20, -37, 50, 1], ![34, -26, 54, 2], ![29, -47, 44, 1],
          ![15, -29, 54, 1], ![48, -44, 44, 2], ![104, -13, 26, 13], ![39, -41, 47, 1],
          ![15, -27, 55, 1], ![18, -27, 55, 1], ![42, -48, 42, 6], ![34, -32, 52, 1],
          ![25, -29, 54, 1], ![20, -24, 56, 4], ![19, -36, 51, 1], ![22, -34, 52, 1],
          ![23, -34, 52, 1], ![51, -42, 45, 3], ![38, -40, 48, 2], ![39, -47, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 0, 0, 49], ![26, -38, 50, 2], ![27, -40, 49, 1], ![35, -25, 55, 1],
          ![29, -21, 57, 1], ![32, -45, 46, 1], ![28, -24, 56, 4], ![19, -26, 56, 1],
          ![27, -51, 42, 3], ![36, -28, 54, 2], ![27, -44, 47, 1], ![23, -39, 50, 1],
          ![23, -26, 56, 1], ![18, -29, 55, 1], ![34, -38, 50, 2], ![15, -15, 60, 3],
          ![25, -31, 54, 1], ![34, -42, 48, 2], ![18, -27, 56, 1], ![27, -31, 54, 1],
          ![5, 1, 64, 1], ![30, -56, 39, 1], ![36, -34, 52, 2], ![19, -32, 54, 1],
          ![24, -36, 52, 1], ![12, -16, 60, 4], ![42, -51, 42, 3], ![25, -40, 50, 1],
          ![26, -40, 50, 1], ![34, -22, 57, 1], ![44, -48, 44, 2], ![39, -52, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -47, 46, 1], ![30, -12, 60, 6], ![14, -26, 57, 1], ![25, -44, 48, 1],
          ![19, -37, 52, 1], ![12, -21, 59, 1], ![72, -56, 32, 8], ![105, -28, 28, 7],
          ![17, -21, 59, 1], ![16, -18, 60, 2], ![34, -42, 49, 1], ![37, -50, 44, 1],
          ![45, -45, 45, 9], ![58, -41, 46, 1], ![30, -22, 58, 2], ![35, -44, 48, 1],
          ![19, -27, 57, 1], ![30, -28, 56, 2], ![34, -46, 47, 1], ![15, -27, 57, 3],
          ![38, -36, 52, 1], ![22, -40, 51, 1], ![30, -48, 46, 2], ![19, -30, 56, 1],
          ![55, -44, 44, 11], ![36, -44, 48, 4], ![24, -47, 47, 1], ![16, -20, 60, 1],
          ![28, -42, 50, 1], ![54, -42, 47, 1], ![42, -30, 54, 6], ![32, -38, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -35, 54, 1], ![20, -20, 60, 2], ![22, -39, 52, 1], ![33, -42, 50, 1],
          ![19, -31, 56, 1], ![36, -45, 48, 3], ![20, -20, 60, 4], ![17, -29, 57, 1],
          ![42, -54, 42, 1], ![20, -14, 62, 2], ![35, -44, 49, 1], ![37, -38, 52, 1],
          ![23, -29, 57, 1], ![32, -39, 52, 1], ![36, -52, 44, 2], ![22, -36, 54, 1],
          ![51, 0, 0, 51], ![38, -52, 44, 2], ![14, -25, 59, 1], ![17, -25, 59, 1],
          ![23, -32, 56, 1], ![25, -42, 51, 1], ![44, -20, 58, 2], ![66, -48, 42, 3],
          ![9, -17, 62, 1], ![40, -56, 40, 8], ![30, -42, 51, 1], ![28, -44, 50, 1],
          ![12, -10, 64, 1], ![20, -35, 55, 1], ![32, -20, 60, 2], ![30, -32, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -39, 53, 1], ![34, -40, 52, 2], ![0, 21, 63, 21], ![39, -35, 54, 1],
          ![35, -36, 54, 1], ![32, -13, 62, 1], ![60, -48, 44, 4], ![18, -24, 60, 1],
          ![37, -49, 47, 1], ![30, -36, 54, 6], ![14, -27, 59, 1], ![43, -41, 51, 1],
          ![19, -27, 59, 1], ![30, -45, 50, 1], ![26, -8, 64, 2], ![44, -50, 46, 1],
          ![35, -39, 53, 1], ![26, -38, 54, 2], ![24, -27, 59, 1], ![40, -36, 54, 1],
          ![21, -15, 63, 3], ![34, -25, 59, 1], ![28, -42, 52, 2], ![25, -49, 48, 1],
          ![33, -31, 57, 1], ![52, 0, 0, 52], ![20, -37, 55, 1], ![39, -48, 48, 3],
          ![17, -33, 57, 1], ![24, -35, 56, 1], ![34, -38, 54, 2], ![35, -49, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -25, 59, 1], ![50, -28, 56, 2], ![14, -21, 62, 1], ![15, -29, 59, 1],
          ![27, -33, 57, 1], ![24, -45, 51, 1], ![48, -72, 24, 12], ![43, -41, 52, 1],
          ![29, -45, 51, 1], ![112, -14, 28, 14], ![18, -34, 57, 1], ![24, -40, 54, 1],
          ![52, -50, 46, 1], ![36, -63, 36, 9], ![34, -30, 58, 2], ![23, -27, 60, 1],
          ![29, -40, 54, 1], ![18, -22, 62, 2], ![33, -22, 61, 1], ![28, -44, 52, 1],
          ![38, -16, 62, 1], ![30, -29, 59, 1], ![50, -44, 50, 2], ![37, -35, 56, 1],
          ![27, -3, 66, 3], ![80, -76, 16, 4], ![22, -41, 54, 1], ![25, -41, 54, 1],
          ![27, -39, 55, 1], ![28, -39, 55, 1], ![24, -28, 60, 2], ![45, -21, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -40, 54, 1], ![26, -28, 60, 2], ![42, -45, 51, 1], ![53, 0, 0, 53],
          ![25, -31, 59, 1], ![29, -50, 49, 1], ![48, -64, 32, 16], ![25, -47, 51, 1],
          ![15, -27, 61, 1], ![20, -38, 56, 2], ![54, -42, 51, 3], ![67, -55, 41, 1],
          ![35, -37, 56, 1], ![30, -31, 59, 1], ![26, -42, 54, 2], ![16, -30, 60, 1],
          ![29, -55, 46, 1], ![42, -24, 60, 6], ![30, -44, 53, 1], ![33, -49, 50, 1],
          ![28, -46, 52, 1], ![37, -30, 59, 1], ![60, -62, 38, 2], ![14, -20, 64, 1],
          ![26, -30, 60, 1], ![28, -52, 48, 4], ![35, -44, 53, 1], ![14, -26, 62, 1],
          ![45, -51, 48, 3], ![42, -41, 54, 1], ![40, -52, 48, 2], ![35, -57, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -50, 50, 1], ![30, -30, 60, 2], ![8, -11, 67, 1], ![30, -30, 60, 3],
          ![49, -7, 63, 7], ![22, -38, 57, 1], ![60, -60, 40, 4], ![35, -50, 50, 1],
          ![43, -49, 50, 1], ![0, 22, 66, 22], ![49, -46, 51, 1], ![25, -44, 54, 1],
          ![28, -26, 62, 1], ![30, -42, 55, 1], ![54, 0, 0, 54], ![30, -44, 54, 1],
          ![25, -32, 60, 1], ![18, -22, 64, 2], ![22, -30, 61, 1], ![30, -54, 48, 1],
          ![34, -40, 56, 1], ![42, -48, 51, 3], ![28, -54, 48, 2], ![35, -44, 54, 1],
          ![27, -39, 57, 1], ![56, -32, 56, 8], ![68, -59, 40, 1], ![37, -40, 56, 1],
          ![27, -35, 59, 1], ![29, -50, 51, 1], ![38, -54, 48, 2], ![29, -35, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -21, 63, 3], ![14, -10, 68, 2], ![18, -29, 62, 1], ![40, -44, 54, 1],
          ![15, -24, 64, 1], ![22, -36, 59, 1], ![72, -44, 48, 4], ![12, -18, 66, 3],
          ![22, -34, 60, 1], ![20, -34, 60, 2], ![18, -32, 61, 1], ![7, 0, 70, 7],
          ![33, -49, 52, 1], ![23, -32, 61, 1], ![26, -34, 60, 2], ![28, -34, 60, 1],
          ![30, -46, 54, 1], ![18, -30, 62, 2], ![36, -63, 42, 3], ![19, -37, 59, 1],
          ![23, -41, 57, 1], ![20, -35, 60, 1], ![24, -30, 62, 2], ![35, -46, 54, 1],
          ![12, -20, 66, 1], ![60, -48, 48, 12], ![26, -45, 55, 1], ![29, -37, 59, 1],
          ![15, -26, 64, 1], ![30, -45, 55, 1], ![14, -26, 64, 2], ![33, -41, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -47, 54, 1], ![34, -50, 52, 2], ![30, -52, 51, 1], ![13, -21, 66, 1],
          ![48, -30, 60, 3], ![34, -37, 59, 1], ![32, -56, 48, 4], ![50, -44, 54, 1],
          ![42, -46, 54, 1], ![28, -40, 58, 2], ![43, -44, 55, 1], ![24, -36, 60, 3],
          ![29, -51, 52, 1], ![23, -24, 65, 1], ![30, -54, 50, 2], ![33, -51, 52, 1],
          ![39, -47, 54, 1], ![54, -28, 60, 2], ![20, -39, 59, 1], ![33, -31, 62, 1],
          ![23, -37, 60, 1], ![30, -56, 49, 1], ![12, 6, 72, 6], ![32, -26, 64, 1],
          ![17, -33, 62, 1], ![32, -36, 60, 4], ![22, -33, 62, 1], ![27, -35, 61, 1],
          ![25, -47, 55, 1], ![27, -30, 63, 3], ![24, -28, 64, 2], ![41, -35, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -33, 62, 1], ![28, -52, 52, 2], ![22, -40, 59, 1], ![43, -19, 65, 1],
          ![35, -39, 59, 1], ![23, -44, 57, 1], ![56, 0, 0, 56], ![37, -45, 56, 1],
          ![39, -36, 60, 3], ![20, -34, 62, 2], ![33, -44, 55, 11], ![29, -46, 56, 1],
          ![39, -45, 56, 1], ![50, -52, 51, 1], ![26, -34, 62, 2], ![81, -63, 36, 9],
          ![17, -30, 64, 1], ![34, -42, 58, 2], ![22, -41, 59, 1], ![25, -41, 59, 1],
          ![23, -37, 61, 1], ![0, 23, 69, 23], ![46, -48, 54, 2], ![51, -68, 34, 17],
          ![37, -33, 62, 1], ![68, -52, 48, 4], ![30, -12, 69, 3], ![49, -37, 59, 1],
          ![39, -46, 56, 1], ![30, -47, 56, 1], ![14, -20, 68, 2], ![33, -39, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -49, 55, 1], ![48, -72, 36, 6], ![38, -36, 61, 1], ![25, -40, 60, 1],
          ![52, -78, 26, 13], ![39, -36, 61, 1], ![52, -68, 40, 4], ![27, -31, 64, 1],
          ![38, -34, 62, 1], ![28, -44, 58, 2], ![29, -46, 57, 1], ![28, -36, 62, 1],
          ![12, -6, 72, 3], ![49, -56, 49, 7], ![18, -32, 64, 2], ![27, -29, 65, 1],
          ![24, -32, 64, 1], ![30, -48, 56, 2], ![26, -50, 55, 1], ![57, 0, 0, 57],
          ![57, -59, 47, 1], ![24, -37, 62, 1], ![54, -48, 54, 2], ![34, -36, 62, 1],
          ![29, -32, 64, 1], ![120, -32, 32, 8], ![26, -30, 65, 1], ![29, -47, 57, 1],
          ![43, -39, 60, 1], ![58, -51, 52, 1], ![18, -6, 72, 6], ![53, -47, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -40, 60, 1], ![40, -48, 56, 2], ![22, -40, 61, 1], ![22, -38, 62, 1],
          ![34, -32, 64, 1], ![66, -75, 33, 3], ![40, -40, 60, 4], ![27, -38, 62, 1],
          ![30, -42, 60, 1], ![44, -66, 44, 2], ![48, -49, 55, 1], ![39, -47, 57, 1],
          ![17, -21, 69, 1], ![18, -32, 65, 1], ![18, -24, 68, 2], ![32, -38, 62, 1],
          ![45, -63, 45, 9], ![38, -32, 64, 2], ![14, -15, 71, 1], ![23, -39, 62, 1],
          ![19, -30, 66, 1], ![24, -45, 59, 1], ![60, -34, 60, 2], ![36, -42, 60, 3],
          ![29, -45, 59, 1], ![60, -44, 56, 4], ![24, -35, 64, 1], ![37, -50, 56, 1],
          ![43, -56, 52, 1], ![35, -52, 55, 1], ![28, -24, 68, 2], ![39, -50, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -39, 62, 1], ![58, 0, 0, 58], ![39, -66, 45, 3], ![16, -20, 70, 1],
          ![23, -44, 60, 1], ![44, -37, 62, 1], ![52, -28, 64, 4], ![22, -36, 64, 1],
          ![35, -14, 70, 7], ![24, -30, 66, 6], ![18, -34, 65, 1], ![32, -44, 60, 1],
          ![27, -36, 64, 1], ![33, -42, 61, 1], ![36, -68, 44, 2], ![18, -32, 66, 1],
          ![20, -32, 66, 1], ![46, -32, 64, 2], ![42, -45, 59, 1], ![23, -41, 62, 1],
          ![39, -63, 48, 3], ![37, -46, 59, 1], ![20, -14, 72, 2], ![30, -52, 56, 1],
          ![29, -41, 62, 1], ![36, -24, 68, 4], ![47, -40, 61, 1], ![51, -24, 66, 3],
          ![35, -52, 56, 1], ![33, -34, 65, 1], ![40, -44, 60, 2], ![39, -30, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -58, 52, 1], ![20, -28, 68, 2], ![42, -46, 59, 1], ![29, -51, 57, 1],
          ![24, -42, 62, 1], ![37, -54, 55, 1], ![0, 24, 72, 24], ![23, -31, 67, 1],
          ![29, -42, 62, 1], ![24, -38, 64, 2], ![38, -41, 62, 1], ![40, -36, 64, 1],
          ![43, -52, 56, 1], ![78, -60, 45, 3], ![58, -70, 42, 2], ![49, -35, 63, 7],
          ![59, 0, 0, 59], ![30, -28, 68, 2], ![19, -32, 67, 1], ![30, -22, 70, 1],
          ![38, -32, 66, 1], ![20, -39, 64, 1], ![36, -42, 62, 2], ![27, -45, 61, 1],
          ![15, -27, 69, 3], ![60, -28, 64, 4], ![28, -47, 60, 1], ![55, -66, 44, 11],
          ![39, -42, 62, 1], ![30, -39, 64, 1], ![38, -50, 58, 2], ![45, -45, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -33, 67, 1], ![34, -60, 52, 2], ![22, -33, 67, 1], ![39, -57, 54, 1],
          ![49, -35, 64, 1], ![34, -67, 47, 1], ![36, -28, 68, 4], ![27, -44, 62, 1],
          ![28, -44, 62, 1], ![26, -44, 62, 2], ![30, -27, 69, 3], ![65, -52, 52, 13],
          ![23, -36, 66, 1], ![40, -47, 60, 1], ![26, -48, 60, 2], ![39, -25, 69, 1],
          ![32, -40, 64, 1], ![54, -72, 36, 18], ![32, -55, 56, 1], ![29, -36, 66, 1],
          ![34, -40, 64, 1], ![34, -50, 59, 1], ![36, -44, 62, 2], ![25, -41, 64, 1],
          ![23, -39, 65, 1], ![128, -16, 32, 16], ![20, -37, 66, 1], ![23, -37, 66, 1],
          ![45, -66, 48, 3], ![53, -26, 67, 1], ![46, -38, 64, 2], ![23, -21, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -47, 61, 1], ![38, -30, 68, 2], ![33, -34, 67, 1], ![69, -57, 51, 3],
          ![42, -44, 62, 1], ![32, -51, 59, 1], ![28, -32, 68, 4], ![24, -42, 64, 1],
          ![34, -62, 52, 1], ![14, -16, 74, 2], ![35, -42, 63, 7], ![29, -46, 62, 1],
          ![37, -51, 59, 1], ![19, -36, 67, 1], ![54, -30, 66, 6], ![39, -70, 46, 1],
          ![26, -50, 60, 1], ![46, -48, 60, 2], ![18, -29, 70, 1], ![34, -42, 64, 1],
          ![49, -55, 56, 1], ![21, -12, 75, 3], ![32, -50, 60, 2], ![35, -50, 60, 1],
          ![13, -24, 72, 1], ![40, -56, 56, 4], ![34, -52, 59, 1], ![41, -25, 70, 1],
          ![39, -46, 62, 1], ![20, -27, 71, 1], ![38, -42, 64, 2], ![16, -30, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -39, 66, 3], ![40, -32, 68, 2], ![39, -52, 59, 1], ![41, -50, 60, 1],
          ![33, -59, 55, 1], ![42, -63, 52, 1], ![48, -40, 64, 4], ![15, -15, 75, 3],
          ![26, -30, 70, 1], ![36, -28, 70, 2], ![25, -42, 65, 1], ![24, -40, 66, 1],
          ![47, -41, 64, 1], ![22, -38, 67, 1], ![28, -44, 64, 2], ![44, -42, 64, 1],
          ![61, 0, 0, 61], ![56, -84, 28, 14], ![63, -36, 63, 9], ![18, -26, 72, 1],
          ![19, -26, 72, 1], ![43, -56, 57, 1], ![32, -30, 70, 2], ![30, -52, 60, 1],
          ![37, -29, 70, 1], ![36, -48, 60, 12], ![25, -34, 69, 1], ![23, -41, 66, 1],
          ![55, -55, 55, 11], ![22, -39, 67, 1], ![38, -44, 64, 2], ![23, -32, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -49, 62, 1], ![50, -50, 60, 2], ![28, -39, 67, 1], ![49, -42, 64, 1],
          ![15, -27, 72, 3], ![37, -38, 67, 1], ![56, -8, 72, 8], ![53, -57, 56, 1],
          ![33, -51, 61, 1], ![36, -62, 54, 2], ![52, -59, 55, 1], ![15, -6, 78, 3],
          ![23, -42, 66, 1], ![27, -44, 65, 1], ![18, -22, 74, 2], ![28, -42, 66, 1],
          ![30, -46, 64, 1], ![50, -58, 56, 2], ![18, -31, 71, 1], ![34, -26, 72, 1],
          ![37, -39, 67, 1], ![22, -36, 69, 1], ![54, -60, 54, 6], ![35, -46, 64, 1],
          ![32, -60, 56, 1], ![60, -56, 56, 4], ![27, -36, 69, 1], ![22, -34, 70, 1],
          ![23, -34, 70, 1], ![66, -75, 42, 3], ![48, -44, 64, 2], ![32, -54, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -54, 60, 1], ![62, 0, 0, 62], ![28, -41, 67, 1], ![29, -41, 67, 1],
          ![19, -37, 69, 1], ![30, -56, 59, 1], ![36, -60, 56, 4], ![40, -42, 66, 1],
          ![39, -42, 66, 3], ![48, -22, 72, 2], ![35, -36, 69, 1], ![49, -40, 66, 1],
          ![49, -28, 70, 7], ![43, -52, 61, 1], ![18, -10, 78, 2], ![21, -30, 72, 3],
          ![17, -25, 74, 1], ![30, -58, 58, 2], ![30, -55, 60, 1], ![39, -51, 62, 1],
          ![33, -29, 72, 1], ![38, -41, 67, 1], ![28, -30, 72, 2], ![19, -31, 72, 1],
          ![39, -41, 67, 1], ![8, 0, 80, 8], ![48, -75, 45, 3], ![38, -34, 70, 1],
          ![15, -26, 74, 1], ![40, -55, 60, 1], ![36, -48, 64, 2], ![15, -29, 73, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -35, 70, 1], ![42, -54, 60, 6], ![28, -31, 72, 1], ![29, -45, 66, 1],
          ![25, -49, 64, 1], ![38, -32, 71, 1], ![16, -20, 76, 4], ![25, -29, 73, 1],
          ![33, -47, 65, 1], ![8, -14, 78, 2], ![34, -45, 66, 1], ![25, -37, 70, 1],
          ![36, -30, 72, 3], ![42, -65, 54, 1], ![26, -32, 72, 2], ![15, -5, 80, 1],
          ![37, -45, 66, 1], ![28, -32, 72, 2], ![23, -44, 67, 1], ![63, 0, 0, 63],
          ![57, -76, 38, 19], ![22, -40, 69, 1], ![24, -42, 68, 2], ![27, -50, 64, 1],
          ![29, -50, 64, 1], ![28, -20, 76, 4], ![74, -55, 56, 1], ![34, -46, 66, 1],
          ![33, -57, 60, 1], ![19, -36, 71, 1], ![78, -102, 6, 6], ![35, -29, 73, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -25, 75, 1], ![34, -42, 68, 2], ![34, -35, 71, 1], ![18, -34, 72, 1],
          ![45, -49, 64, 1], ![36, -57, 60, 3], ![12, -8, 80, 4], ![27, -49, 65, 1],
          ![37, -54, 62, 1], ![36, -54, 62, 2], ![34, -56, 61, 1], ![33, -47, 66, 1],
          ![33, -49, 65, 1], ![20, -37, 71, 1], ![48, -40, 68, 2], ![15, -27, 75, 1],
          ![27, -15, 78, 3], ![30, -34, 72, 2], ![136, -17, 34, 17], ![17, -30, 74, 1],
          ![37, -51, 64, 1], ![44, -31, 72, 1], ![0, 26, 78, 26], ![21, -27, 75, 3],
          ![77, -36, 64, 1], ![20, -24, 76, 4], ![26, -50, 65, 1], ![25, -40, 70, 1],
          ![26, -40, 70, 1], ![33, -46, 67, 1], ![46, -54, 62, 2], ![35, -57, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -39, 70, 1], ![28, -52, 64, 2], ![30, -42, 69, 3], ![49, -50, 64, 1],
          ![23, -36, 72, 1], ![32, -59, 60, 1], ![64, 0, 0, 64], ![45, -51, 64, 1],
          ![25, -31, 74, 1], ![60, -42, 66, 6], ![38, -59, 60, 1], ![33, -56, 62, 1],
          ![34, -56, 62, 1], ![44, -77, 44, 11], ![70, -56, 56, 14], ![23, -26, 76, 1],
          ![35, -61, 59, 1], ![46, -38, 70, 2], ![38, -64, 57, 1], ![33, -36, 72, 1],
          ![135, -36, 36, 9], ![30, -34, 73, 1], ![44, -68, 54, 2], ![43, -34, 72, 1],
          ![40, -40, 70, 1], ![60, -48, 64, 4], ![44, -71, 52, 1], ![15, -21, 78, 3],
          ![23, -42, 70, 1], ![23, -24, 77, 1], ![32, -60, 60, 2], ![28, -42, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![59, -55, 61, 1], ![50, -62, 58, 2], ![30, -52, 65, 1], ![22, -38, 72, 1],
          ![39, -36, 72, 1], ![34, -62, 59, 1], ![60, -72, 48, 12], ![27, -38, 72, 1],
          ![37, -50, 66, 1], ![28, -54, 64, 2], ![30, -30, 75, 1], ![45, -60, 60, 1],
          ![39, -50, 66, 1], ![30, -30, 75, 3], ![54, -62, 58, 2], ![29, -45, 69, 1],
          ![23, -41, 71, 1], ![18, -34, 74, 2], ![32, -49, 67, 1], ![33, -49, 67, 1],
          ![23, -39, 72, 1], ![14, 7, 84, 7], ![38, -64, 58, 2], ![27, -39, 72, 1],
          ![27, -51, 66, 3], ![56, -64, 56, 8], ![23, -32, 75, 1], ![33, -41, 71, 1],
          ![37, -45, 69, 1], ![34, -55, 64, 1], ![30, -22, 78, 2], ![54, -48, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -30, 76, 1], ![52, -60, 60, 2], ![25, -42, 71, 1], ![22, -30, 76, 1],
          ![39, -55, 64, 1], ![42, -49, 67, 1], ![68, -56, 60, 4], ![35, -62, 60, 1],
          ![33, -52, 66, 1], ![48, -54, 64, 2], ![42, -51, 66, 3], ![42, -38, 72, 1],
          ![40, -62, 60, 1], ![37, -46, 69, 1], ![58, -52, 64, 2], ![30, -56, 64, 1],
          ![32, -56, 64, 1], ![48, -36, 72, 6], ![26, -45, 70, 1], ![29, -47, 69, 1],
          ![27, -36, 74, 1], ![28, -51, 67, 1], ![46, -32, 74, 2], ![39, -61, 61, 1],
          ![59, -25, 74, 1], ![36, -68, 56, 4], ![34, -51, 67, 1], ![25, -39, 73, 1],
          ![51, -27, 75, 3], ![41, -70, 55, 1], ![38, -40, 72, 2], ![47, -38, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -52, 66, 1], ![20, -20, 80, 2], ![55, -52, 65, 1], ![60, -60, 60, 3],
          ![29, -57, 64, 1], ![20, -35, 75, 1], ![20, -20, 80, 4], ![24, -42, 72, 1],
          ![28, -32, 76, 1], ![28, -50, 68, 2], ![26, -35, 75, 1], ![29, -42, 72, 1],
          ![39, -57, 64, 1], ![34, -52, 67, 1], ![66, 0, 0, 66], ![39, -41, 72, 1],
          ![56, -84, 42, 7], ![44, -40, 72, 2], ![44, -65, 59, 1], ![34, -42, 72, 1],
          ![50, -56, 64, 1], ![0, 27, 81, 27], ![20, -28, 78, 2], ![25, -49, 69, 1],
          ![27, -45, 71, 1], ![56, -68, 56, 4], ![24, -25, 79, 1], ![52, -56, 64, 1],
          ![35, -35, 75, 1], ![39, -52, 65, 13], ![34, -58, 64, 2], ![35, -49, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![57, -51, 66, 3], ![34, -38, 74, 2], ![20, -29, 78, 1], ![29, -31, 77, 1],
          ![49, -57, 64, 1], ![20, -37, 75, 1], ![40, -16, 80, 8], ![75, -51, 63, 3],
          ![25, -37, 75, 1], ![60, -74, 52, 2], ![45, -66, 59, 1], ![39, -55, 66, 1],
          ![27, -44, 72, 1], ![22, -35, 76, 1], ![26, -44, 72, 2], ![39, -62, 62, 1],
          ![51, -45, 70, 1], ![30, -52, 68, 2], ![42, -60, 63, 3], ![33, -44, 72, 1],
          ![27, -40, 74, 1], ![37, -50, 69, 1], ![36, -48, 70, 2], ![21, -7, 84, 7],
          ![33, -56, 66, 1], ![60, -60, 60, 12], ![38, -54, 67, 1], ![32, -40, 74, 1],
          ![25, -47, 71, 1], ![28, -49, 70, 1], ![40, -52, 68, 2], ![39, -56, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -29, 78, 1], ![56, -64, 60, 2], ![22, -41, 74, 1], ![67, 0, 0, 67],
          ![27, -45, 72, 3], ![22, -34, 77, 1], ![20, -36, 76, 4], ![23, -39, 75, 1],
          ![37, -51, 69, 1], ![44, -48, 70, 2], ![38, -49, 70, 1], ![39, -66, 60, 3],
          ![39, -40, 74, 1], ![39, -32, 77, 1], ![18, -12, 84, 2], ![24, -46, 72, 1],
          ![26, -50, 70, 1], ![60, -64, 60, 2], ![38, -57, 66, 1], ![33, -59, 65, 1],
          ![24, -42, 74, 1], ![30, -44, 73, 1], ![144, -18, 36, 18], ![35, -50, 70, 1],
          ![29, -42, 74, 1], ![56, -40, 72, 8], ![26, -40, 75, 1], ![43, -57, 66, 1],
          ![35, -61, 64, 1], ![42, -45, 72, 3], ![50, -82, 48, 2], ![45, -47, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -42, 74, 1], ![38, -54, 68, 2], ![24, -47, 72, 1], ![41, -50, 70, 1],
          ![29, -47, 72, 1], ![23, -36, 77, 1], ![48, -60, 64, 4], ![19, -22, 82, 1],
          ![27, -33, 78, 3], ![46, -64, 62, 2], ![34, -47, 72, 1], ![48, -64, 62, 1],
          ![20, -34, 78, 1], ![42, -39, 75, 1], ![18, -34, 78, 2], ![39, -63, 63, 3],
          ![29, -57, 67, 1], ![58, -42, 72, 2], ![28, -35, 77, 7], ![57, -63, 62, 1],
          ![19, -37, 77, 1], ![19, -32, 79, 1], ![36, -62, 64, 2], ![35, -27, 80, 1],
          ![28, -52, 70, 1], ![68, 0, 0, 68], ![45, -72, 57, 3], ![33, -52, 70, 1],
          ![30, -44, 74, 1], ![47, -80, 51, 1], ![46, -68, 60, 2], ![22, -40, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 76, 1], ![42, -6, 84, 6], ![44, -57, 67, 1], ![49, -46, 72, 1],
          ![35, -44, 74, 1], ![22, -38, 77, 1], ![88, -64, 56, 4], ![58, -32, 76, 1],
          ![38, -66, 62, 1], ![48, -62, 64, 2], ![24, -45, 74, 1], ![27, -45, 74, 1],
          ![21, -3, 87, 3], ![34, -32, 79, 1], ![38, -34, 78, 2], ![44, -66, 62, 1],
          ![29, -55, 69, 1], ![30, -30, 80, 2], ![42, -58, 67, 1], ![24, -36, 78, 3],
          ![37, -49, 72, 1], ![38, -51, 71, 1], ![32, -30, 80, 2], ![39, -51, 71, 1],
          ![14, -26, 82, 1], ![0, 28, 84, 28], ![42, -71, 59, 1], ![44, -60, 66, 1],
          ![33, -59, 67, 1], ![37, -38, 77, 1], ![42, -48, 72, 6], ![99, -77, 44, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -46, 74, 1], ![58, -54, 68, 2], ![49, -50, 71, 1], ![25, -42, 76, 1],
          ![19, -35, 79, 1], ![36, -27, 81, 3], ![40, -48, 72, 8], ![35, -46, 74, 1],
          ![30, -42, 76, 1], ![36, -54, 70, 2], ![54, -47, 72, 1], ![37, -46, 74, 1],
          ![30, -32, 80, 1], ![44, -45, 74, 1], ![30, -58, 68, 2], ![25, -49, 73, 1],
          ![69, 0, 0, 69], ![46, -28, 80, 2], ![26, -45, 75, 1], ![49, -55, 69, 1],
          ![33, -51, 72, 1], ![30, -45, 75, 1], ![40, -58, 68, 2], ![63, -9, 81, 9],
          ![38, -42, 76, 1], ![28, -20, 84, 4], ![27, -36, 79, 1], ![23, -31, 81, 1],
          ![49, -37, 77, 1], ![42, -44, 75, 1], ![46, -54, 70, 2], ![23, -34, 80, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block060Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -39, 78, 1], ![66, -68, 60, 2], ![30, -57, 69, 3], ![41, -55, 70, 1],
          ![33, -41, 77, 1], ![38, -64, 65, 1], ![52, -64, 64, 4], ![43, -51, 72, 1],
          ![33, -61, 67, 1], ![54, -60, 66, 6], ![44, -51, 72, 1], ![41, -45, 75, 1],
          ![55, -44, 74, 1], ![20, -35, 80, 1], ![36, -52, 72, 2], ![45, -49, 73, 1],
          ![35, -39, 78, 1], ![38, -52, 72, 2], ![26, -35, 80, 1], ![43, -61, 67, 1],
          ![63, -84, 42, 21], ![44, -61, 67, 1], ![28, -40, 78, 2], ![25, -47, 75, 1],
          ![45, -45, 75, 1], ![64, -96, 32, 16], ![30, -47, 75, 1], ![39, -63, 66, 3],
          ![29, -55, 71, 1], ![32, -55, 71, 1], ![38, -60, 68, 2], ![41, -65, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block060_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 60
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block061Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -55, 70, 1], ![74, -52, 68, 2], ![35, -32, 81, 1], ![35, -57, 70, 1],
          ![35, -35, 80, 1], ![34, -67, 64, 1], ![48, -84, 48, 12], ![39, -67, 64, 1],
          ![65, -78, 52, 13], ![38, -40, 78, 2], ![40, -57, 70, 1], ![29, -50, 74, 1],
          ![24, -46, 76, 1], ![30, -12, 87, 3], ![14, -26, 84, 2], ![32, -54, 72, 1],
          ![33, -54, 72, 1], ![30, -54, 72, 2], ![54, -61, 67, 1], ![33, -46, 76, 1],
          ![43, -47, 75, 1], ![32, -63, 67, 1], ![24, -42, 78, 2], ![37, -63, 67, 1],
          ![9, 0, 90, 9], ![36, -4, 88, 4], ![39, -56, 71, 1], ![63, -35, 77, 7],
          ![19, -27, 84, 1], ![34, -60, 69, 1], ![46, -34, 80, 2], ![15, -27, 84, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block061_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 61
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block062Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![55, -77, 55, 11], ![34, -42, 78, 2], ![30, -47, 76, 1], ![33, -49, 75, 1],
          ![59, -41, 76, 1], ![42, -65, 66, 1], ![60, -28, 80, 4], ![47, -63, 67, 1],
          ![33, -57, 71, 1], ![44, -58, 70, 2], ![42, -33, 81, 3], ![25, -41, 79, 1],
          ![47, -54, 72, 1], ![38, -57, 71, 1], ![46, -58, 70, 2], ![48, -54, 72, 1],
          ![37, -59, 70, 1], ![42, -54, 72, 6], ![26, -50, 75, 1], ![29, -52, 74, 1],
          ![35, -61, 69, 1], ![30, -54, 73, 1], ![28, -52, 74, 2], ![34, -52, 74, 1],
          ![29, -56, 72, 1], ![72, -56, 68, 4], ![34, -36, 81, 1], ![45, -57, 71, 1],
          ![66, -72, 60, 3], ![34, -46, 77, 1], ![30, -34, 82, 2], ![38, -56, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block062_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 62
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 063 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block063Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![71, 0, 0, 71], ![50, -62, 68, 2], ![0, 29, 87, 29], ![42, -66, 66, 3],
          ![35, -60, 70, 1], ![152, -19, 38, 19], ![56, -32, 80, 8], ![33, -37, 81, 1],
          ![47, -19, 85, 1], ![54, -40, 78, 2], ![34, -62, 69, 1], ![41, -60, 70, 1],
          ![35, -37, 81, 1], ![45, -54, 73, 1], ![72, -48, 72, 6], ![39, -70, 64, 1],
          ![40, -44, 78, 1], ![64, -60, 68, 2], ![42, -33, 82, 1], ![24, -36, 82, 1],
          ![44, -70, 64, 1], ![30, -57, 72, 3], ![42, -56, 70, 14], ![35, -29, 84, 1],
          ![28, -36, 82, 1], ![60, -68, 64, 4], ![22, -25, 86, 1], ![29, -50, 76, 1],
          ![25, -31, 84, 1], ![38, -66, 67, 1], ![54, -90, 48, 2], ![43, -69, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block063_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 63
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block063Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 064 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block064Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -39, 81, 3], ![40, -40, 80, 2], ![49, -62, 69, 1], ![41, -40, 80, 1],
          ![32, -58, 72, 1], ![30, -44, 79, 1], ![40, -40, 80, 4], ![45, -57, 72, 3],
          ![37, -58, 72, 1], ![52, -60, 70, 2], ![34, -60, 71, 1], ![30, -42, 80, 1],
          ![54, -56, 72, 1], ![35, -44, 79, 1], ![26, -32, 84, 2], ![27, -49, 77, 1],
          ![33, -62, 70, 1], ![28, -32, 84, 2], ![36, -39, 81, 3], ![22, -38, 82, 1],
          ![33, -49, 77, 1], ![41, -70, 65, 1], ![64, -58, 70, 2], ![27, -38, 82, 1],
          ![37, -55, 74, 1], ![72, 0, 0, 72], ![32, -59, 72, 1], ![39, -55, 74, 1],
          ![39, -51, 76, 1], ![63, -70, 63, 7], ![54, -38, 80, 2], ![32, -38, 82, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block064_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 64
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block064Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 065 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block065Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -61, 71, 1], ![66, -58, 70, 2], ![30, -30, 85, 1], ![28, -52, 76, 1],
          ![75, -57, 69, 3], ![42, -59, 72, 1], ![56, -64, 68, 4], ![30, -56, 74, 1],
          ![32, -56, 74, 1], ![30, -48, 78, 2], ![30, -46, 79, 1], ![27, -48, 78, 3],
          ![27, -44, 80, 1], ![38, -54, 75, 1], ![26, -44, 80, 2], ![65, -65, 65, 13],
          ![57, -35, 81, 1], ![30, -44, 80, 2], ![63, -44, 77, 1], ![33, -44, 80, 1],
          ![53, -37, 81, 1], ![30, -42, 81, 1], ![60, -84, 54, 6], ![39, -41, 81, 1],
          ![25, -49, 78, 1], ![52, -28, 84, 4], ![24, -47, 79, 1], ![33, -51, 77, 1],
          ![29, -47, 79, 1], ![60, -57, 72, 3], ![30, -22, 88, 2], ![29, -35, 84, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block065_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 65
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block065Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 066 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block066Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -49, 78, 1], ![44, -60, 72, 2], ![34, -47, 79, 1], ![35, -59, 73, 1],
          ![49, -65, 69, 1], ![40, -55, 75, 1], ![16, -24, 88, 4], ![33, -61, 72, 1],
          ![51, -39, 81, 3], ![8, -10, 92, 2], ![40, -49, 78, 1], ![29, -30, 86, 1],
          ![39, -61, 72, 1], ![42, -66, 69, 1], ![66, -74, 62, 2], ![72, -66, 66, 3],
          ![23, -31, 86, 1], ![66, -88, 44, 22], ![22, -34, 85, 1], ![73, 0, 0, 73],
          ![57, -59, 72, 1], ![34, -41, 82, 1], ![76, -72, 62, 2], ![19, -37, 84, 1],
          ![49, -63, 70, 7], ![48, -84, 56, 4], ![63, -72, 63, 9], ![41, -65, 70, 1],
          ![18, -32, 86, 1], ![50, -66, 69, 1], ![26, -42, 82, 2], ![29, -37, 84, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block066_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 66
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block066Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 067 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block067Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![53, -64, 70, 1], ![30, -36, 84, 6], ![50, -81, 59, 1], ![33, -31, 86, 1],
          ![25, -47, 80, 1], ![30, -57, 75, 1], ![80, -64, 64, 16], ![52, -38, 82, 1],
          ![35, -57, 75, 1], ![44, -50, 78, 2], ![50, -49, 78, 1], ![35, -59, 74, 1],
          ![57, -60, 72, 3], ![50, -65, 70, 1], ![26, -38, 84, 2], ![53, -41, 81, 1],
          ![51, -65, 70, 1], ![46, -62, 72, 2], ![42, -55, 76, 1], ![39, -57, 75, 3],
          ![55, -55, 75, 1], ![32, -63, 72, 1], ![48, -62, 72, 2], ![37, -63, 72, 1],
          ![29, -56, 76, 1], ![64, -40, 80, 4], ![20, -39, 84, 1], ![45, -59, 74, 1],
          ![25, -39, 84, 1], ![29, -46, 81, 1], ![42, -36, 84, 6], ![91, -119, 7, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block067_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 67
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block067Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 068 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block068Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -60, 74, 1], ![34, -48, 80, 2], ![33, -46, 81, 1], ![37, -60, 74, 1],
          ![23, -37, 85, 1], ![54, -42, 81, 3], ![32, -48, 80, 4], ![47, -63, 72, 1],
          ![33, -44, 82, 1], ![60, -48, 78, 2], ![47, -80, 61, 1], ![44, -56, 76, 1],
          ![27, -49, 80, 1], ![32, -51, 79, 1], ![74, 0, 0, 74], ![33, -57, 76, 1],
          ![51, -57, 75, 3], ![36, -64, 72, 2], ![32, -59, 75, 1], ![27, -35, 86, 1],
          ![68, -102, 34, 17], ![34, -66, 71, 1], ![76, -52, 74, 2], ![51, -63, 72, 3],
          ![35, -61, 74, 1], ![16, 8, 96, 8], ![40, -51, 79, 1], ![49, -60, 74, 1],
          ![59, -47, 79, 1], ![40, -61, 74, 1], ![46, -64, 72, 2], ![25, -41, 84, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block068_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 68
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block068Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 069 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block069Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -50, 80, 1], ![54, -70, 68, 2], ![54, -51, 78, 3], ![53, -67, 70, 1],
          ![35, -54, 78, 1], ![16, -25, 90, 1], ![36, -40, 84, 4], ![28, -46, 82, 1],
          ![29, -46, 82, 1], ![18, -24, 90, 6], ![35, -60, 75, 1], ![47, -61, 74, 1],
          ![40, -54, 78, 1], ![42, -70, 69, 1], ![58, -70, 68, 2], ![47, -44, 82, 1],
          ![23, -37, 86, 1], ![34, -30, 88, 2], ![77, -44, 77, 11], ![41, -50, 80, 1],
          ![66, -72, 66, 3], ![35, -64, 73, 1], ![28, -42, 84, 2], ![29, -57, 77, 1],
          ![45, -54, 78, 1], ![52, -48, 80, 4], ![70, -49, 77, 7], ![45, -18, 90, 9],
          ![53, -59, 75, 1], ![48, -67, 71, 1], ![44, -72, 68, 2], ![39, -57, 77, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block069_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 69
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block069Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 070 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block070Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![65, -76, 64, 1], ![46, -62, 74, 2], ![50, -67, 71, 1], ![37, -71, 69, 1],
          ![43, -66, 72, 1], ![48, -69, 70, 1], ![108, -84, 48, 12], ![44, -46, 82, 1],
          ![50, -54, 78, 1], ![68, -62, 72, 2], ![30, -54, 79, 1], ![39, -47, 82, 1],
          ![45, -41, 84, 1], ![24, -27, 90, 3], ![34, -32, 88, 2], ![35, -52, 80, 1],
          ![49, -66, 72, 1], ![50, -50, 80, 2], ![37, -58, 77, 1], ![41, -70, 70, 1],
          ![38, -52, 80, 1], ![37, -50, 81, 1], ![40, -70, 70, 2], ![39, -60, 76, 1],
          ![45, -33, 87, 3], ![40, -16, 92, 4], ![38, -62, 75, 1], ![19, -37, 87, 1],
          ![42, -60, 76, 1], ![25, -42, 85, 1], ![70, -44, 80, 2], ![45, -42, 84, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block070_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 70
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block070Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 071 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block071Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -51, 81, 1], ![70, -84, 56, 14], ![28, -49, 82, 1], ![33, -51, 81, 1],
          ![22, -40, 86, 1], ![32, -49, 82, 1], ![64, -96, 48, 8], ![27, -40, 86, 1],
          ![37, -59, 77, 1], ![52, -70, 70, 2], ![45, -72, 69, 3], ![49, -47, 82, 1],
          ![29, -45, 84, 1], ![22, -38, 87, 1], ![38, -74, 68, 2], ![16, -30, 90, 1],
          ![54, -46, 82, 1], ![54, -66, 72, 6], ![38, -42, 85, 1], ![65, -61, 74, 1],
          ![28, -54, 80, 1], ![30, -56, 79, 1], ![48, -74, 68, 2], ![47, -80, 64, 1],
          ![39, -65, 74, 1], ![16, -8, 96, 4], ![52, -91, 52, 13], ![37, -54, 80, 1],
          ![63, -45, 81, 9], ![50, -40, 85, 1], ![34, -50, 82, 2], ![23, -39, 87, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block071_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 71
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block071Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 072 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block072Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -62, 76, 1], ![30, -30, 90, 2], ![0, 31, 93, 31], ![30, -30, 90, 3],
          ![38, -72, 70, 1], ![37, -38, 87, 1], ![76, 0, 0, 76], ![35, -46, 84, 1],
          ![47, -49, 82, 1], ![84, -38, 80, 2], ![30, -55, 80, 1], ![29, -57, 79, 1],
          ![28, -42, 86, 1], ![34, -57, 79, 1], ![30, -30, 90, 6], ![53, -61, 76, 1],
          ![35, -59, 78, 1], ![34, -66, 74, 2], ![38, -71, 71, 1], ![39, -57, 79, 1],
          ![47, -85, 61, 1], ![30, -21, 93, 3], ![44, -28, 90, 2], ![69, -92, 46, 23],
          ![39, -51, 82, 1], ![24, -8, 96, 8], ![50, -56, 79, 1], ![50, -62, 76, 1],
          ![56, -42, 84, 7], ![44, -57, 79, 1], ![50, -54, 80, 2], ![49, -71, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block072_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 72
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block072Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 073 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block073Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![54, -78, 66, 3], ![80, -88, 56, 2], ![40, -65, 75, 1], ![23, -41, 87, 1],
          ![34, -52, 82, 1], ![22, -36, 89, 1], ![88, -100, 44, 4], ![57, -78, 66, 3],
          ![39, -67, 74, 1], ![34, -60, 78, 2], ![34, -62, 77, 1], ![49, -57, 79, 1],
          ![39, -52, 82, 1], ![55, -56, 79, 1], ![34, -48, 84, 2], ![35, -69, 73, 1],
          ![18, -34, 90, 1], ![36, -48, 84, 2], ![66, -30, 87, 3], ![57, -49, 82, 1],
          ![51, -55, 80, 1], ![50, -65, 75, 1], ![44, -60, 78, 2], ![33, -57, 80, 1],
          ![44, -52, 82, 1], ![60, -84, 60, 12], ![29, -42, 87, 1], ![37, -55, 81, 1],
          ![45, -45, 85, 1], ![54, -57, 79, 1], ![30, -34, 90, 2], ![47, -74, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block073_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 73
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block073Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 074 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block074Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![55, -59, 78, 1], ![24, -40, 88, 2], ![24, -45, 86, 1], ![77, 0, 0, 77],
          ![48, -30, 90, 3], ![48, -71, 72, 1], ![48, -56, 80, 4], ![49, -71, 72, 1],
          ![49, -52, 82, 1], ![44, -68, 74, 2], ![42, -79, 67, 1], ![51, -60, 78, 3],
          ![32, -54, 82, 1], ![34, -56, 81, 1], ![30, -54, 82, 2], ![35, -67, 75, 1],
          ![45, -32, 90, 1], ![34, -58, 80, 2], ![38, -56, 81, 1], ![34, -50, 84, 1],
          ![39, -72, 72, 1], ![39, -60, 79, 1], ![90, -72, 66, 6], ![28, -46, 86, 1],
          ![29, -46, 86, 1], ![52, -88, 60, 4], ![42, -60, 79, 1], ![42, -54, 82, 1],
          ![39, -50, 84, 1], ![45, -54, 81, 9], ![46, -72, 72, 2], ![23, -31, 92, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block074_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 74
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block074Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 075 of representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block075Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -66, 76, 1], ![48, -72, 72, 2], ![43, -64, 77, 1], ![42, -50, 84, 1],
          ![33, -59, 80, 1], ![32, -51, 84, 1], ![32, -40, 88, 8], ![37, -59, 80, 1],
          ![39, -12, 96, 3], ![52, -100, 50, 2], ![47, -64, 77, 1], ![35, -39, 89, 1],
          ![37, -51, 84, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block075_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code 75
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block075Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Witnesses :
    Fin 76 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block008Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block018Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block027Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block037Witnesses])))
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block046Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block056Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block058Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block059Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block060Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block061Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block062Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block063Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block064Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block065Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block066Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block067Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block068Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block069Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block070Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block071Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block072Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block073Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block074Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block075Witnesses])))

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165_checked :
    ∀ b : Fin 76,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block059_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block060_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block061_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block062_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block063_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block064_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block065_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block066_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block067_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block068_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block069_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block070_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block071_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block072_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block073_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block074_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Block075_checked

/-- The checked finite certificate for representative 165. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative165_checked

/-- Escalation code for representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 5, 8)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![3, -3, 1, 1], ![3, 0, 0, 3], ![4, -2, 3, 1],
          ![5, -3, 3, 1], ![4, 0, 0, 4], ![5, -3, 4, 1], ![3, -2, 5, 1], ![6, -6, 2, 2],
          ![4, 1, 6, 1], ![4, -2, 6, 1], ![3, -3, 6, 1], ![6, -3, 6, 1], ![6, 0, 0, 6],
          ![3, -5, 6, 1], ![1, 0, 8, 1], ![8, -4, 6, 2], ![14, -3, 4, 1], ![7, 0, 0, 7],
          ![5, -3, 8, 1], ![9, -9, 3, 3], ![10, -6, 6, 2], ![5, -5, 8, 1], ![4, -3, 9, 1],
          ![8, 0, 0, 8], ![9, 1, 9, 1], ![3, -2, 10, 1], ![5, -2, 10, 1], ![1, 1, 11, 1],
          ![10, -6, 8, 2], ![11, -4, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![6, -4, 10, 2], ![3, -3, 11, 1], ![5, -8, 9, 1], ![4, -4, 11, 1],
          ![15, -3, 9, 1], ![12, -12, 4, 4], ![12, -6, 9, 3], ![8, -5, 11, 1],
          ![8, 2, 12, 2], ![15, -7, 9, 1], ![4, -7, 11, 1], ![3, -5, 12, 1],
          ![9, -7, 11, 1], ![8, -4, 12, 2], ![6, -10, 10, 1], ![11, 0, 0, 11],
          ![6, -6, 12, 2], ![15, -9, 9, 3], ![6, -5, 13, 1], ![5, -2, 14, 1],
          ![4, -3, 14, 1], ![12, -6, 12, 2], ![4, -4, 14, 1], ![4, -7, 13, 1],
          ![12, 0, 0, 12], ![9, -7, 13, 1], ![5, -8, 13, 1], ![8, -10, 12, 1],
          ![19, -7, 11, 1], ![6, -10, 12, 2], ![5, -7, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -14, 10, 1], ![2, 0, 16, 2], ![10, -7, 14, 1], ![13, 0, 0, 13],
          ![15, -9, 12, 3], ![10, -15, 10, 1], ![16, -8, 12, 4], ![9, -9, 14, 1],
          ![8, -7, 15, 1], ![28, -6, 8, 2], ![16, -15, 10, 1], ![9, -6, 15, 3],
          ![11, -4, 16, 1], ![13, -15, 11, 1], ![14, 0, 0, 14], ![14, -12, 13, 1],
          ![10, -13, 13, 1], ![10, -6, 16, 2], ![8, -15, 12, 1], ![8, -8, 16, 1],
          ![11, -10, 15, 1], ![4, -3, 18, 1], ![18, -18, 6, 6], ![9, -13, 14, 1],
          ![13, -8, 16, 1], ![20, -12, 12, 4], ![11, -15, 13, 1], ![10, -12, 15, 1],
          ![9, -14, 14, 1], ![12, 3, 18, 3], ![10, -10, 16, 2], ![11, -16, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -12, 15, 1], ![8, -6, 18, 2], ![11, -19, 11, 1], ![8, -10, 17, 1],
          ![5, -8, 18, 1], ![8, 1, 20, 1], ![16, 0, 0, 16], ![13, -10, 17, 1],
          ![12, -6, 18, 3], ![18, 2, 18, 2], ![5, -7, 19, 1], ![8, -7, 19, 1],
          ![6, -10, 18, 1], ![15, -15, 15, 1], ![6, -4, 20, 2], ![9, -9, 18, 3],
          ![10, -8, 19, 1], ![10, -4, 20, 2], ![8, -15, 16, 1], ![17, 0, 0, 17],
          ![5, -7, 20, 1], ![21, -21, 7, 7], ![2, 2, 22, 2], ![11, -20, 13, 1],
          ![14, -9, 19, 1], ![20, -12, 16, 4], ![18, -9, 18, 3], ![8, -15, 17, 1],
          ![7, -9, 20, 1], ![13, -15, 17, 1], ![22, -8, 18, 2], ![8, -12, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -10, 20, 1], ![18, 0, 0, 18], ![13, -19, 15, 1], ![8, -8, 21, 1],
          ![11, -18, 16, 1], ![10, -15, 18, 1], ![12, -8, 20, 4], ![16, -18, 16, 1],
          ![14, -13, 19, 1], ![6, -6, 22, 2], ![16, -15, 18, 1], ![8, -10, 21, 1],
          ![9, -15, 18, 3], ![16, -19, 16, 1], ![10, -16, 18, 2], ![13, -10, 21, 1],
          ![19, 0, 0, 19], ![8, -8, 22, 2], ![28, -15, 16, 1], ![3, 0, 24, 3],
          ![8, -14, 20, 1], ![14, -23, 14, 1], ![30, -6, 18, 2], ![10, -18, 18, 1],
          ![20, -12, 20, 1], ![24, -24, 8, 8], ![10, -15, 20, 1], ![10, -17, 19, 1],
          ![11, -4, 24, 1], ![-2, 5, 26, 1], ![24, -12, 18, 6], ![9, -14, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -14, 21, 1], ![16, -10, 22, 2], ![8, -7, 24, 1], ![10, -10, 23, 1],
          ![11, -10, 23, 1], ![42, -9, 12, 3], ![16, 4, 24, 4], ![13, -17, 20, 1],
          ![18, -24, 15, 1], ![30, -14, 18, 2], ![18, -23, 16, 1], ![16, -19, 19, 1],
          ![9, -12, 23, 1], ![5, -7, 25, 1], ![8, -14, 22, 2], ![4, -4, 26, 1],
          ![21, 0, 0, 21], ![6, -10, 24, 2], ![21, -19, 19, 1], ![14, -17, 21, 1],
          ![13, -19, 20, 1], ![20, -7, 24, 1], ![18, -14, 22, 2], ![15, -9, 24, 3],
          ![8, -12, 24, 1], ![16, -8, 24, 4], ![4, -7, 26, 1], ![13, -12, 24, 1],
          ![10, -10, 25, 1], ![11, -15, 23, 1], ![12, -20, 20, 2], ![8, -8, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -19, 21, 1], ![22, 0, 0, 22], ![27, -27, 9, 9], ![9, -14, 24, 1],
          ![11, -14, 24, 1], ![19, -19, 21, 1], ![12, -12, 24, 4], ![16, -16, 23, 1],
          ![8, -10, 26, 1], ![30, -18, 18, 6], ![19, -23, 19, 1], ![14, -17, 23, 1],
          ![13, -10, 26, 1], ![28, -19, 20, 1], ![12, -10, 26, 2], ![16, -24, 19, 1],
          ![8, -14, 25, 1], ![10, -4, 28, 2], ![14, -3, 28, 1], ![23, 0, 0, 23],
          ![15, -15, 24, 3], ![4, -7, 28, 1], ![8, -6, 28, 2], ![28, -14, 21, 7],
          ![4, -4, 29, 1], ![24, -12, 24, 4], ![15, -15, 25, 1], ![12, -9, 27, 3],
          ![10, -8, 28, 1], ![13, -23, 21, 1], ![8, -8, 28, 2], ![15, -18, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -20, 23, 1], ![8, -14, 26, 2], ![15, -3, 29, 1], ![10, -17, 25, 1],
          ![11, -19, 24, 1], ![14, -19, 24, 1], ![24, 0, 0, 24], ![21, -20, 23, 1],
          ![16, -21, 23, 1], ![18, -14, 26, 2], ![13, -7, 29, 1], ![21, -24, 21, 1],
          ![16, -10, 28, 1], ![27, 3, 27, 3], ![10, -16, 26, 2], ![14, -8, 29, 1],
          ![18, -25, 21, 1], ![16, -20, 24, 2], ![13, -19, 25, 1], ![14, -9, 29, 1],
          ![9, -13, 28, 1], ![17, -19, 25, 1], ![38, -14, 22, 2], ![17, -4, 30, 1],
          ![9, -6, 30, 3], ![12, -20, 24, 4], ![19, -23, 23, 1], ![13, -22, 24, 1],
          ![15, -22, 24, 1], ![34, -27, 18, 1], ![10, -14, 28, 2], ![15, -6, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -12, 29, 1], ![16, -28, 20, 2], ![16, -19, 26, 1], ![10, -13, 29, 1],
          ![15, -23, 24, 1], ![16, -15, 28, 1], ![4, 0, 32, 4], ![11, -16, 28, 1],
          ![16, -25, 23, 1], ![20, -14, 28, 2], ![3, 3, 33, 3], ![16, -16, 28, 1],
          ![8, -12, 30, 1], ![29, -23, 23, 1], ![26, 0, 0, 26], ![13, -12, 30, 1],
          ![20, -13, 29, 1], ![30, -18, 24, 6], ![35, -21, 21, 7], ![19, -14, 29, 1],
          ![26, -28, 21, 1], ![9, -3, 33, 1], ![20, -30, 20, 2], ![14, -22, 26, 1],
          ![8, -14, 30, 1], ![32, -16, 24, 8], ![26, -15, 28, 1], ![17, -24, 25, 1],
          ![33, -12, 27, 3], ![30, -23, 24, 1], ![18, -18, 28, 2], ![13, -23, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -12, 31, 1], ![16, -14, 30, 2], ![33, -33, 11, 11], ![27, 0, 0, 27],
          ![10, -18, 29, 1], ![23, -35, 17, 1], ![56, -12, 16, 4], ![15, -27, 24, 1],
          ![9, -14, 31, 1], ![32, -30, 20, 2], ![20, -27, 24, 1], ![14, -14, 31, 1],
          ![11, -21, 28, 1], ![14, -3, 34, 1], ![18, -12, 30, 6], ![15, -17, 30, 1],
          ![26, -25, 25, 1], ![22, -8, 32, 2], ![19, -19, 29, 1], ![11, -10, 33, 1],
          ![21, -21, 28, 1], ![9, -9, 33, 3], ![26, -30, 22, 2], ![5, -8, 34, 1],
          ![20, -27, 25, 1], ![28, 0, 0, 28], ![6, 1, 36, 1], ![24, -19, 29, 1],
          ![13, -19, 30, 1], ![14, -23, 28, 1], ![28, -24, 26, 2], ![17, -19, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -24, 27, 3], ![20, -26, 26, 2], ![20, -23, 28, 1], ![11, -20, 30, 1],
          ![11, -18, 31, 1], ![6, -3, 36, 1], ![20, -12, 32, 4], ![12, -12, 33, 3],
          ![4, -4, 36, 1], ![16, -30, 24, 2], ![13, -7, 35, 1], ![9, -4, 36, 1],
          ![21, -20, 30, 1], ![15, -23, 29, 1], ![16, -16, 32, 2], ![15, -25, 28, 1],
          ![29, 0, 0, 29], ![22, -20, 30, 2], ![45, -9, 27, 3], ![6, -10, 35, 1],
          ![13, -22, 30, 1], ![21, -19, 31, 1], ![8, -6, 36, 2], ![11, -16, 33, 1],
          ![18, -20, 31, 1], ![36, -36, 12, 12], ![25, -23, 29, 1], ![11, -14, 34, 1],
          ![16, -10, 35, 1], ![21, -15, 33, 1], ![18, -26, 28, 2], ![8, -12, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -17, 33, 1], ![26, -16, 32, 2], ![14, -27, 28, 1], ![21, -16, 33, 1],
          ![36, -18, 27, 9], ![33, -35, 21, 1], ![40, -24, 24, 8], ![14, -18, 33, 1],
          ![15, -18, 33, 1], ![22, -30, 26, 2], ![24, -27, 28, 1], ![24, -15, 33, 3],
          ![8, -14, 35, 1], ![13, -23, 31, 1], ![20, -24, 30, 2], ![15, -25, 30, 1],
          ![18, -23, 31, 1], ![18, -28, 28, 2], ![15, -27, 29, 1], ![10, -15, 35, 1],
          ![35, -21, 28, 7], ![24, -7, 36, 1], ![24, 6, 36, 6], ![10, -18, 34, 1],
          ![16, -20, 33, 1], ![20, -20, 32, 4], ![4, -7, 38, 1], ![29, -34, 24, 1],
          ![15, -28, 29, 1], ![45, -21, 27, 3], ![22, -32, 26, 2], ![11, -19, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![30, -24, 30, 2], ![16, -19, 34, 1], ![21, -30, 28, 1],
          ![16, -14, 36, 1], ![8, -15, 36, 1], ![16, -12, 36, 4], ![14, -22, 33, 1],
          ![12, -21, 33, 3], ![22, -38, 22, 2], ![25, -15, 35, 1], ![19, -22, 33, 1],
          ![25, -27, 30, 1], ![18, -15, 36, 1], ![16, -20, 34, 2], ![9, -15, 36, 3],
          ![14, -23, 33, 1], ![10, -16, 36, 2], ![13, -19, 35, 1], ![14, -27, 31, 1],
          ![9, -17, 36, 1], ![39, -39, 13, 13], ![16, 2, 40, 2], ![17, -29, 30, 1],
          ![8, -15, 37, 1], ![32, 0, 0, 32], ![27, -21, 33, 3], ![21, -14, 35, 7],
          ![11, -18, 36, 1], ![25, -23, 33, 1], ![26, -20, 34, 2], ![16, -18, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -15, 37, 1], ![24, -12, 36, 6], ![14, -23, 34, 1], ![16, -25, 33, 1],
          ![11, -19, 36, 1], ![14, -19, 36, 1], ![36, 4, 36, 4], ![18, -32, 29, 1],
          ![16, -29, 31, 1], ![10, -14, 38, 2], ![23, -15, 37, 1], ![13, -22, 35, 1],
          ![18, -30, 30, 3], ![24, -23, 34, 1], ![16, -14, 38, 2], ![15, -15, 38, 1],
          ![26, -25, 33, 1], ![12, -20, 36, 2], ![1, 5, 43, 1], ![33, 0, 0, 33],
          ![11, -10, 40, 1], ![20, -7, 40, 1], ![30, -30, 30, 2], ![16, -16, 38, 1],
          ![9, -14, 39, 1], ![12, -8, 40, 4], ![20, -35, 28, 1], ![14, -14, 39, 1],
          ![35, -33, 28, 1], ![23, -39, 25, 1], ![18, -18, 36, 6], ![17, -24, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -20, 37, 1], ![20, -16, 38, 2], ![36, -39, 24, 1], ![20, -28, 33, 1],
          ![14, -18, 38, 1], ![45, -27, 27, 9], ![20, -8, 40, 4], ![13, -23, 36, 1],
          ![16, -25, 35, 1], ![16, -30, 32, 2], ![18, -27, 34, 1], ![20, -25, 35, 1],
          ![8, -14, 40, 1], ![24, -39, 26, 1], ![34, 0, 0, 34], ![23, -27, 34, 1],
          ![18, -15, 39, 3], ![10, -14, 40, 2], ![30, -15, 38, 1], ![11, -20, 38, 1],
          ![19, -24, 36, 1], ![25, -43, 23, 1], ![42, -42, 14, 14], ![15, -6, 42, 3],
          ![14, -18, 39, 1], ![4, 4, 44, 4], ![36, -19, 36, 1], ![24, -24, 36, 1],
          ![11, -21, 38, 1], ![30, -27, 34, 1], ![22, -40, 26, 2], ![19, -29, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -19, 39, 1], ![28, -18, 38, 2], ![12, -9, 42, 3], ![20, -37, 29, 1],
          ![13, -17, 40, 1], ![19, -19, 39, 1], ![40, -24, 32, 8], ![24, -18, 39, 1],
          ![8, -15, 41, 1], ![36, -18, 36, 6], ![13, -15, 41, 1], ![28, -27, 35, 1],
          ![31, -24, 36, 1], ![26, -15, 40, 1], ![16, -30, 34, 2], ![15, -23, 38, 1],
          ![18, -25, 37, 1], ![14, -18, 40, 2], ![15, 5, 45, 1], ![26, -19, 39, 1],
          ![12, -12, 42, 3], ![8, -7, 44, 1], ![26, -30, 34, 2], ![17, -19, 40, 1],
          ![30, -18, 39, 1], ![44, -16, 36, 4], ![24, -23, 38, 1], ![12, -21, 39, 3],
          ![11, -20, 40, 1], ![28, 7, 42, 7], ![16, -24, 38, 2], ![20, -22, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -18, 41, 1], ![12, -20, 40, 2], ![31, -19, 39, 1], ![14, -23, 39, 1],
          ![23, -22, 39, 1], ![18, -15, 42, 1], ![36, 0, 0, 36], ![21, -29, 36, 1],
          ![20, -23, 39, 1], ![26, -38, 30, 2], ![5, -7, 45, 1], ![16, -19, 41, 1],
          ![19, -33, 34, 1], ![27, -21, 39, 3], ![16, -16, 42, 2], ![15, -22, 40, 1],
          ![18, -30, 36, 1], ![22, -36, 32, 2], ![21, -35, 33, 1], ![18, -32, 35, 1],
          ![44, -22, 33, 11], ![25, -35, 33, 1], ![20, -30, 36, 2], ![24, -24, 39, 1],
          ![15, -24, 39, 3], ![24, -16, 40, 8], ![29, -23, 39, 1], ![11, -16, 43, 1],
          ![28, -30, 36, 1], ![28, -15, 42, 1], ![32, -36, 32, 2], ![24, -30, 36, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -25, 37, 1], ![28, -26, 38, 2], ![39, -19, 39, 1], ![37, 0, 0, 37],
          ![14, -22, 41, 1], ![29, -19, 41, 1], ![12, -12, 44, 4], ![13, -20, 42, 1],
          ![19, -22, 41, 1], ![32, -30, 36, 2], ![57, -21, 33, 3], ![10, -18, 43, 1],
          ![15, -25, 40, 1], ![13, -23, 41, 1], ![16, -20, 42, 2], ![15, -12, 45, 1],
          ![18, -23, 41, 1], ![18, -30, 36, 6], ![23, -27, 39, 1], ![23, -20, 42, 1],
          ![21, -33, 36, 1], ![25, -27, 39, 1], ![32, -38, 32, 2], ![14, -24, 41, 1],
          ![28, -14, 42, 7], ![20, -32, 36, 4], ![4, -3, 48, 1], ![28, -27, 39, 1],
          ![15, -21, 42, 3], ![39, -39, 31, 1], ![26, -20, 42, 2], ![19, -34, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -34, 36, 1], ![38, 0, 0, 38], ![18, -27, 40, 1], ![24, -42, 30, 3],
          ![15, -18, 44, 1], ![31, -35, 35, 1], ![16, -16, 44, 4], ![23, -27, 40, 1],
          ![16, -21, 43, 1], ![56, -30, 32, 2], ![31, -23, 41, 1], ![26, -29, 39, 1],
          ![34, -22, 41, 1], ![16, -19, 44, 1], ![6, 0, 48, 6], ![9, -14, 46, 1],
          ![14, -22, 43, 1], ![16, -28, 40, 2], ![5, -3, 49, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Witnesses :
    Fin 19 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block018Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166_checked :
    ∀ b : Fin 19,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Block018_checked

/-- The checked finite certificate for representative 166. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative166_checked

end Freely290
