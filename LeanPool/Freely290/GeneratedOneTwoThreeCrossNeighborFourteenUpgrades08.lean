/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationCore

/-! # Generated one two three cross neighbor fourteen upgrades 08

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 3)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![3, -1, 3, 1], ![3, 0, 0, 3], ![2, -2, 4, 1],
          ![3, -3, 4, 1], ![4, 0, 0, 4], ![2, -3, 5, 1], ![8, -3, 4, 1], ![6, -2, 6, 2],
          ![3, 0, 7, 1], ![6, -5, 5, 1], ![1, 2, 8, 1], ![3, -5, 6, 1], ![6, 0, 0, 6],
          ![6, -7, 5, 1], ![8, -8, 4, 1], ![4, -4, 8, 2], ![7, -8, 5, 1], ![7, 0, 0, 7],
          ![0, 1, 10, 1], ![9, -3, 9, 3], ![6, -6, 8, 2], ![2, -2, 10, 1], ![8, -6, 8, 1],
          ![8, 0, 0, 8], ![3, 0, 11, 1], ![5, -4, 10, 1], ![6, -8, 8, 1], ![5, -5, 10, 1],
          ![4, -6, 10, 2], ![3, 0, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![16, -6, 8, 2], ![3, -5, 11, 1], ![2, -3, 12, 1], ![8, -5, 11, 1],
          ![7, -3, 12, 1], ![12, -4, 12, 4], ![6, -6, 12, 3], ![0, 4, 14, 1],
          ![6, 0, 14, 2], ![7, -13, 7, 1], ![7, -6, 12, 1], ![6, -10, 10, 1],
          ![5, -7, 12, 1], ![12, -10, 10, 2], ![6, -2, 14, 1], ![11, 0, 0, 11],
          ![2, 4, 16, 2], ![9, -9, 12, 3], ![8, -13, 9, 1], ![7, -12, 10, 1],
          ![13, -15, 7, 1], ![6, -10, 12, 2], ![5, -6, 14, 1], ![8, -10, 12, 1],
          ![12, 0, 0, 12], ![11, -8, 13, 1], ![16, -12, 10, 1], ![6, -5, 15, 1],
          ![10, -4, 15, 1], ![12, -14, 10, 2], ![10, -5, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -12, 12, 1], ![16, -16, 8, 2], ![7, -7, 15, 1], ![13, 0, 0, 13],
          ![6, -9, 15, 3], ![7, -8, 15, 1], ![8, -8, 16, 4], ![14, -11, 13, 1],
          ![8, -15, 11, 1], ![14, -16, 10, 2], ![3, -1, 18, 1], ![24, -9, 12, 3],
          ![12, -11, 14, 1], ![11, -17, 10, 1], ![14, 0, 0, 14], ![11, -12, 14, 1],
          ![12, -12, 14, 1], ![0, 2, 20, 2], ![17, -17, 10, 1], ![12, -18, 10, 1],
          ![6, -5, 18, 1], ![7, -12, 15, 1], ![18, -6, 18, 6], ![10, -5, 18, 1],
          ![8, -6, 18, 1], ![12, -12, 16, 4], ![7, -13, 15, 1], ![5, 0, 20, 1],
          ![12, -13, 15, 1], ![9, 0, 21, 3], ![4, -4, 20, 2], ![6, -2, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -3, 20, 1], ![16, -12, 16, 2], ![7, -3, 20, 1], ![6, -7, 19, 1],
          ![12, -11, 17, 1], ![11, -15, 15, 1], ![16, 0, 0, 16], ![10, -10, 18, 1],
          ![18, -15, 15, 3], ![6, 0, 22, 2], ![11, -8, 19, 1], ![18, -3, 19, 1],
          ![16, -17, 14, 1], ![7, -7, 20, 1], ![10, -8, 20, 2], ![3, 6, 24, 3],
          ![20, -15, 15, 1], ![12, -16, 16, 2], ![7, -1, 22, 1], ![17, 0, 0, 17],
          ![8, -13, 18, 1], ![21, -7, 21, 7], ![10, -10, 20, 2], ![10, -2, 22, 1],
          ![16, -7, 20, 1], ![8, -12, 20, 4], ![9, -15, 18, 3], ![11, -10, 20, 1],
          ![8, -5, 22, 1], ![17, -11, 19, 1], ![6, 0, 24, 2], ![10, -15, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -10, 20, 1], ![18, 0, 0, 18], ![13, -5, 22, 1], ![12, -6, 22, 1],
          ![11, -12, 20, 1], ![5, -5, 23, 1], ![32, -12, 16, 4], ![14, -16, 18, 1],
          ![18, -17, 17, 1], ![6, -10, 22, 2], ![8, -6, 23, 1], ![17, -12, 20, 1],
          ![18, -21, 15, 3], ![21, -13, 19, 1], ![4, -6, 24, 2], ![30, -11, 17, 1],
          ![19, 0, 0, 19], ![16, -10, 22, 2], ![15, -16, 19, 1], ![24, -24, 12, 3],
          ![10, -11, 22, 1], ![11, -17, 19, 1], ![14, -6, 24, 2], ![10, -6, 24, 1],
          ![8, -12, 22, 1], ![24, -8, 24, 8], ![17, -17, 19, 1], ![13, -12, 22, 1],
          ![6, -8, 24, 1], ![7, -13, 22, 1], ![12, -12, 24, 6], ![12, -13, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -17, 20, 1], ![0, 8, 28, 2], ![13, -11, 23, 1], ![16, -17, 20, 1],
          ![6, -7, 25, 1], ![21, -24, 15, 3], ![12, 0, 28, 4], ![14, -21, 18, 1],
          ![21, -20, 18, 1], ![14, -26, 14, 2], ![7, -11, 24, 1], ![10, -11, 24, 1],
          ![12, -23, 17, 1], ![23, -3, 24, 1], ![14, -12, 24, 2], ![7, -12, 24, 1],
          ![21, 0, 0, 21], ![12, -20, 20, 2], ![15, -21, 19, 1], ![1, 0, 28, 1],
          ![11, -20, 20, 1], ![11, -15, 23, 1], ![10, -14, 24, 2], ![0, 3, 30, 3],
          ![17, -12, 24, 1], ![24, -20, 20, 4], ![7, -6, 27, 1], ![16, -13, 24, 1],
          ![18, -17, 22, 1], ![11, -12, 25, 1], ![12, -4, 28, 2], ![20, -17, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -7, 27, 1], ![22, 0, 0, 22], ![27, -9, 27, 9], ![12, -13, 25, 1],
          ![15, 0, 28, 1], ![23, -17, 22, 1], ![4, 8, 32, 4], ![10, -16, 24, 1],
          ![12, -16, 24, 1], ![18, -18, 24, 6], ![23, -23, 19, 1], ![13, -20, 22, 1],
          ![22, -22, 20, 1], ![17, -23, 20, 1], ![16, -26, 18, 2], ![6, -8, 28, 1],
          ![8, -8, 28, 1], ![14, -24, 20, 2], ![25, -25, 18, 1], ![23, 0, 0, 23],
          ![6, -6, 30, 3], ![17, -21, 22, 1], ![26, -30, 14, 2], ![14, -14, 28, 7],
          ![16, -18, 24, 1], ![12, -20, 24, 4], ![17, -11, 27, 1], ![24, -18, 24, 3],
          ![22, -21, 22, 1], ![6, -8, 29, 1], ![10, -12, 28, 2], ![14, -21, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -22, 22, 1], ![16, -20, 24, 2], ![12, -18, 25, 1], ![14, -11, 28, 1],
          ![16, -7, 29, 1], ![27, -6, 27, 1], ![24, 0, 0, 24], ![6, -7, 30, 1],
          ![8, -15, 27, 1], ![22, -16, 26, 2], ![13, -15, 27, 1], ![12, -21, 24, 1],
          ![7, -8, 30, 1], ![9, 0, 33, 3], ![32, -24, 20, 2], ![12, -11, 29, 1],
          ![16, -23, 23, 1], ![12, -10, 30, 2], ![7, -12, 29, 1], ![12, -22, 24, 1],
          ![30, -15, 25, 1], ![21, -23, 23, 1], ![20, -8, 30, 2], ![10, -10, 30, 1],
          ![15, -12, 30, 3], ![24, -28, 20, 4], ![15, -15, 28, 1], ![16, -15, 28, 1],
          ![18, -17, 27, 1], ![12, -18, 27, 1], ![20, -10, 30, 2], ![18, -24, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -26, 22, 1], ![16, -24, 24, 2], ![16, -22, 25, 1], ![12, -12, 30, 1],
          ![18, -16, 28, 1], ![8, -10, 31, 1], ![32, -32, 16, 4], ![18, -27, 22, 1],
          ![16, -12, 30, 1], ![14, -14, 30, 2], ![15, -15, 30, 3], ![11, -18, 28, 1],
          ![13, -18, 28, 1], ![25, -15, 28, 1], ![26, 0, 0, 26], ![17, -6, 32, 1],
          ![17, -28, 22, 1], ![12, -18, 30, 6], ![21, -21, 28, 7], ![12, -17, 29, 1],
          ![12, -21, 27, 1], ![15, -21, 27, 1], ![14, -16, 30, 2], ![17, -26, 24, 1],
          ![11, -2, 34, 1], ![16, -16, 32, 8], ![11, -18, 29, 1], ![16, -25, 25, 1],
          ![9, 0, 36, 3], ![15, -22, 27, 1], ![28, -22, 26, 2], ![20, -15, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -12, 32, 1], ![16, -30, 22, 2], ![33, -11, 33, 11], ![27, 0, 0, 27],
          ![18, -30, 22, 1], ![13, -15, 31, 1], ![28, -32, 20, 4], ![26, -32, 20, 1],
          ![12, -13, 32, 1], ![6, -2, 36, 2], ![30, -24, 25, 1], ![18, -15, 31, 1],
          ![30, -26, 24, 1], ![21, -17, 30, 1], ![48, -18, 24, 6], ![14, -11, 33, 1],
          ![24, -21, 28, 1], ![24, -22, 28, 2], ![20, -30, 23, 1], ![8, -15, 32, 1],
          ![26, -28, 24, 1], ![9, -15, 33, 3], ![22, -34, 20, 2], ![32, -21, 27, 1],
          ![20, -21, 29, 1], ![28, 0, 0, 28], ![12, -22, 29, 1], ![12, -16, 32, 1],
          ![10, -11, 34, 1], ![23, -23, 28, 1], ![22, -24, 28, 2], ![31, -28, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -9, 36, 3], ![24, -24, 28, 2], ![21, -35, 20, 1], ![12, -12, 34, 1],
          ![10, -15, 33, 1], ![23, -15, 32, 1], ![0, 4, 40, 4], ![24, -15, 33, 3],
          ![18, -17, 32, 1], ![34, -34, 20, 2], ![15, -27, 27, 1], ![16, -22, 30, 1],
          ![17, -22, 30, 1], ![14, -16, 33, 1], ![24, -36, 20, 2], ![14, -26, 28, 1],
          ![29, 0, 0, 29], ![12, -10, 36, 2], ![21, -9, 36, 3], ![26, -25, 28, 1],
          ![22, -12, 34, 1], ![23, -20, 31, 1], ![14, -24, 30, 2], ![28, -23, 29, 1],
          ![8, -10, 36, 1], ![36, -12, 36, 12], ![11, -18, 33, 1], ![36, -35, 20, 1],
          ![10, -16, 34, 1], ![16, -18, 33, 1], ![20, -10, 36, 2], ![15, -16, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -24, 30, 1], ![16, -12, 36, 2], ![20, -26, 29, 1], ![16, -28, 28, 1],
          ![18, -18, 36, 9], ![15, -25, 30, 1], ![24, -24, 32, 8], ![16, -17, 34, 1],
          ![20, -21, 32, 1], ![14, -26, 30, 2], ![11, -20, 33, 1], ![0, 12, 42, 3],
          ![13, -18, 34, 1], ![23, -30, 27, 1], ![10, 0, 40, 2], ![14, -6, 38, 1],
          ![20, -22, 32, 1], ![24, -26, 30, 2], ![31, -32, 25, 1], ![12, -23, 32, 1],
          ![14, -21, 35, 7], ![13, -25, 31, 1], ![18, 0, 42, 6], ![18, -25, 31, 1],
          ![8, -15, 36, 1], ![8, -8, 40, 4], ![13, -15, 36, 1], ![22, -23, 32, 1],
          ![6, -10, 38, 1], ![21, -39, 21, 3], ![12, -4, 40, 2], ![25, -30, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![4, -6, 40, 2], ![23, -32, 27, 1], ![17, -28, 30, 1],
          ![12, -21, 34, 1], ![15, -21, 34, 1], ![32, -24, 32, 4], ![18, -23, 33, 1],
          ![21, -18, 36, 3], ![14, -6, 40, 2], ![17, -33, 27, 1], ![31, -30, 28, 1],
          ![22, -33, 27, 1], ![11, -20, 35, 1], ![12, -14, 38, 2], ![18, -30, 30, 3],
          ![15, -26, 32, 1], ![24, -22, 34, 2], ![10, -16, 37, 1], ![20, -26, 32, 1],
          ![21, -22, 34, 1], ![39, -13, 39, 13], ![22, -30, 30, 2], ![16, -23, 34, 1],
          ![16, -25, 33, 1], ![32, 0, 0, 32], ![15, -21, 36, 3], ![56, -21, 28, 7],
          ![32, -33, 27, 1], ![11, -12, 39, 1], ![20, -20, 36, 2], ![25, -30, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -20, 36, 1], ![36, -30, 30, 6], ![12, -18, 37, 1], ![20, -17, 37, 1],
          ![18, -20, 36, 1], ![13, -13, 39, 1], ![12, 0, 44, 4], ![14, -16, 38, 1],
          ![12, -23, 35, 1], ![22, -16, 38, 2], ![17, -23, 35, 1], ![16, -10, 40, 1],
          ![18, -6, 42, 3], ![23, -30, 31, 1], ![36, -6, 38, 2], ![7, -12, 40, 1],
          ![22, -23, 35, 1], ![32, -34, 28, 2], ![15, -24, 35, 1], ![33, 0, 0, 33],
          ![17, -26, 34, 1], ![28, -30, 31, 1], ![14, -14, 40, 2], ![27, -32, 30, 1],
          ![16, -18, 38, 1], ![20, -16, 40, 4], ![17, -33, 30, 1], ![12, -21, 37, 1],
          ![16, -25, 35, 1], ![31, -22, 35, 1], ![6, 12, 48, 6], ![20, -25, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 28, 1], ![40, -30, 30, 2], ![27, -33, 30, 1], ![23, -18, 38, 1],
          ![16, -17, 39, 1], ![27, -27, 36, 9], ![24, -32, 32, 4], ![15, -20, 38, 1],
          ![16, -28, 34, 1], ![14, -2, 44, 2], ![20, -22, 37, 1], ![21, -28, 34, 1],
          ![32, -33, 30, 1], ![20, -30, 33, 1], ![34, 0, 0, 34], ![14, -21, 38, 1],
          ![24, -39, 27, 3], ![16, -26, 36, 2], ![21, -15, 40, 1], ![12, -2, 44, 1],
          ![23, -32, 32, 1], ![31, -25, 35, 1], ![42, -14, 42, 14], ![21, -36, 30, 3],
          ![16, -17, 40, 1], ![20, -20, 40, 4], ![23, -21, 38, 1], ![26, -27, 35, 1],
          ![24, -31, 33, 1], ![27, -27, 35, 1], ![20, -4, 44, 2], ![30, -32, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -25, 36, 1], ![32, -14, 40, 2], ![39, -45, 21, 3], ![18, -25, 37, 1],
          ![18, -23, 38, 1], ![15, -29, 35, 1], ![16, -24, 40, 8], ![20, -29, 35, 1],
          ![12, -7, 44, 1], ![18, -30, 36, 6], ![13, -11, 43, 1], ![14, -11, 43, 1],
          ![22, -31, 34, 1], ![16, -22, 39, 1], ![22, -20, 40, 2], ![15, -20, 40, 1],
          ![16, -20, 40, 1], ![16, -10, 44, 2], ![20, -30, 35, 1], ![28, -25, 37, 1],
          ![15, -18, 42, 3], ![13, -23, 39, 1], ![34, -22, 38, 2], ![18, -27, 37, 1],
          ![18, -23, 39, 1], ![12, 0, 48, 4], ![21, -25, 38, 1], ![24, -30, 36, 3],
          ![26, -32, 34, 1], ![21, 0, 49, 7], ![20, -30, 36, 2], ![14, -26, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -22, 40, 1], ![30, -20, 40, 2], ![21, -33, 34, 1], ![10, -15, 43, 1],
          ![18, -30, 36, 1], ![22, -28, 37, 1], ![36, 0, 0, 36], ![21, -22, 40, 1],
          ![23, -30, 36, 1], ![26, -10, 44, 2], ![22, -32, 35, 1], ![17, -12, 44, 1],
          ![26, -35, 33, 1], ![33, -24, 39, 3], ![24, -12, 44, 2], ![31, -20, 40, 1],
          ![28, -30, 36, 1], ![22, -24, 40, 2], ![18, -16, 43, 1], ![27, -22, 40, 1],
          ![22, -22, 44, 11], ![23, -36, 33, 1], ![10, -10, 46, 2], ![35, -36, 32, 1],
          ![48, -36, 30, 3], ![64, -24, 32, 8], ![11, -12, 45, 1], ![5, 0, 48, 1],
          ![18, -20, 42, 1], ![37, -43, 27, 1], ![28, -32, 36, 2], ![18, -15, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -24, 40, 1], ![36, -34, 34, 2], ![15, -21, 42, 1], ![37, 0, 0, 37],
          ![20, -31, 37, 1], ![23, -40, 31, 1], ![12, -20, 44, 4], ![20, -21, 42, 1],
          ![32, -38, 32, 1], ![16, -12, 46, 2], ![30, -12, 45, 3], ![16, -30, 38, 1],
          ![27, -36, 34, 1], ![11, -20, 43, 1], ![34, -24, 40, 2], ![10, -15, 45, 1],
          ![20, -22, 42, 1], ![36, -42, 30, 6], ![23, -32, 37, 1], ![16, -27, 40, 1],
          ![12, -23, 42, 1], ![27, -21, 42, 1], ![42, -26, 38, 2], ![18, -31, 38, 1],
          ![42, -35, 35, 7], ![8, -12, 48, 4], ![31, -35, 35, 1], ![28, -40, 32, 1],
          ![30, -15, 45, 3], ![30, -32, 37, 1], ![60, -22, 34, 2], ![14, -6, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -35, 36, 1], ![38, 0, 0, 38], ![23, -35, 36, 1], ![24, -36, 36, 3],
          ![24, -21, 43, 1], ![15, -11, 47, 1], ![32, -20, 44, 4], ![22, -37, 35, 1],
          ![28, -35, 36, 1], ![30, -32, 38, 2], ![13, -23, 43, 1], ![16, -23, 43, 1],
          ![46, -25, 38, 1], ![7, -13, 47, 1], ![48, -48, 24, 6], ![18, -33, 38, 1],
          ![40, -24, 40, 1], ![20, -22, 44, 2], ![23, -33, 38, 1], ![15, -26, 42, 1],
          ![17, -26, 42, 1], ![21, -21, 45, 3], ![22, -34, 38, 2], ![21, -30, 40, 1],
          ![16, -22, 44, 1], ![28, -12, 48, 4], ![11, -20, 45, 1], ![30, -31, 39, 1],
          ![25, -30, 40, 1], ![33, -21, 43, 1], ![20, -12, 48, 2], ![7, 14, 56, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 0, 39], ![16, -24, 44, 2], ![22, -36, 37, 1], ![18, -23, 44, 1],
          ![18, -33, 39, 1], ![21, -33, 39, 1], ![48, -16, 48, 16], ![18, -27, 45, 9],
          ![31, -30, 40, 1], ![34, -34, 38, 2], ![23, -23, 44, 1], ![16, -13, 48, 1],
          ![26, -25, 43, 1], ![12, -22, 45, 1], ![26, -24, 44, 2], ![22, -32, 40, 1],
          ![26, -23, 44, 1], ![12, -16, 48, 2], ![21, -24, 45, 3], ![35, -30, 40, 1],
          ![26, -32, 40, 1], ![11, -15, 48, 1], ![14, -26, 44, 2], ![12, -23, 45, 1],
          ![24, -36, 38, 1], ![24, -24, 48, 12], ![28, -26, 43, 1], ![22, -33, 40, 1],
          ![42, -23, 42, 1], ![23, -17, 47, 1], ![24, -26, 44, 2], ![22, -23, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -26, 44, 1], ![24, -34, 40, 2], ![15, -24, 45, 1], ![20, -26, 44, 1],
          ![42, -33, 39, 3], ![23, -28, 43, 1], ![0, 16, 56, 4], ![38, -33, 39, 1],
          ![28, -40, 36, 1], ![26, -22, 46, 2], ![26, -28, 43, 1], ![24, -45, 33, 3],
          ![38, -27, 42, 1], ![18, -20, 47, 1], ![32, -34, 40, 2], ![22, -31, 42, 1],
          ![20, -25, 45, 1], ![12, -14, 50, 2], ![41, -33, 39, 1], ![20, -35, 40, 1],
          ![26, -38, 38, 1], ![17, -21, 47, 1], ![42, -48, 30, 6], ![18, -28, 44, 1],
          ![26, -35, 40, 1], ![24, 0, 56, 8], ![21, -35, 42, 7], ![31, -38, 38, 1],
          ![23, -32, 42, 1], ![9, -3, 54, 3], ![28, -42, 36, 2], ![33, -38, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 0, 41], ![42, -40, 36, 2], ![20, -22, 47, 1], ![18, -31, 43, 1],
          ![26, -18, 48, 1], ![33, -33, 44, 11], ![28, -52, 28, 4], ![22, -33, 42, 1],
          ![72, -27, 36, 9], ![14, -22, 48, 2], ![16, -18, 49, 1], ![14, -21, 48, 1],
          ![31, -28, 44, 1], ![27, -33, 42, 1], ![20, -22, 48, 2], ![36, -33, 42, 3],
          ![32, -41, 37, 1], ![24, -46, 34, 2], ![22, -28, 45, 1], ![31, -18, 48, 1],
          ![30, -40, 38, 1], ![51, -17, 51, 17], ![46, -6, 48, 2], ![12, -17, 50, 1],
          ![24, -21, 48, 1], ![28, -24, 48, 4], ![33, -51, 30, 3], ![20, -31, 44, 1],
          ![18, -33, 43, 1], ![21, -33, 43, 1], ![14, -24, 48, 2], ![18, -35, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -23, 48, 1], ![42, 0, 0, 42], ![21, -17, 50, 1], ![12, -21, 49, 1],
          ![17, -18, 50, 1], ![16, -30, 45, 1], ![24, -40, 40, 4], ![28, -35, 42, 1],
          ![21, -32, 44, 1], ![30, -42, 38, 2], ![20, -26, 47, 1], ![30, -29, 45, 1],
          ![33, -36, 42, 3], ![12, -22, 49, 1], ![2, 0, 56, 2], ![27, -32, 44, 1],
          ![25, -36, 42, 1], ![22, -40, 40, 2], ![15, -27, 47, 1], ![36, -36, 42, 3],
          ![15, -20, 50, 1], ![27, -26, 47, 1], ![22, -30, 46, 2], ![30, -36, 42, 1],
          ![20, -25, 48, 1], ![20, -28, 48, 4], ![25, -35, 43, 1], ![26, -35, 43, 1],
          ![28, -43, 38, 1], ![25, -37, 42, 1], ![0, 6, 60, 6], ![14, -26, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -15, 52, 1], ![34, -24, 48, 2], ![22, -28, 47, 1], ![43, 0, 0, 43],
          ![30, -37, 42, 1], ![51, -51, 30, 3], ![48, -40, 40, 8], ![26, -26, 52, 13],
          ![16, -22, 50, 1], ![14, -12, 54, 2], ![27, -28, 47, 1], ![30, -25, 48, 1],
          ![28, -23, 49, 1], ![35, -35, 43, 1], ![32, -26, 48, 2], ![22, -22, 50, 1],
          ![36, -54, 30, 3], ![36, -34, 44, 2], ![43, -33, 43, 1], ![12, -18, 52, 1],
          ![7, -12, 54, 1], ![31, -43, 39, 1], ![22, -24, 50, 2], ![18, -15, 54, 3],
          ![27, -42, 40, 1], ![24, -8, 56, 4], ![23, -30, 47, 1], ![20, -36, 44, 1],
          ![42, -49, 35, 7], ![14, -16, 53, 1], ![40, -34, 44, 2], ![22, -18, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -24, 50, 1], ![20, -14, 54, 2], ![21, -36, 45, 3], ![20, -31, 47, 1],
          ![16, -27, 49, 1], ![28, -38, 43, 1], ![44, 0, 0, 44], ![16, -25, 50, 1],
          ![25, -24, 50, 1], ![54, -18, 54, 18], ![31, -38, 43, 1], ![27, -18, 52, 1],
          ![31, -28, 48, 1], ![11, -18, 53, 1], ![24, -26, 50, 2], ![26, -27, 49, 1],
          ![20, -30, 48, 1], ![30, 0, 56, 2], ![23, -32, 47, 1], ![39, -26, 48, 1],
          ![30, -15, 54, 3], ![23, -28, 49, 1], ![46, -34, 44, 2], ![21, -38, 44, 1],
          ![23, -38, 44, 1], ![8, 16, 64, 8], ![26, -28, 49, 1], ![24, -18, 54, 3],
          ![50, -36, 42, 1], ![30, -32, 47, 1], ![20, -32, 48, 2], ![30, -30, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -31, 48, 1], ![24, -32, 48, 2], ![15, -20, 53, 1], ![56, -56, 28, 7],
          ![25, -42, 42, 1], ![31, -40, 43, 1], ![36, -36, 48, 12], ![42, -36, 44, 1],
          ![11, -18, 54, 1], ![46, -46, 38, 2], ![35, -32, 47, 1], ![14, -21, 53, 1],
          ![24, -41, 43, 1], ![21, -39, 45, 3], ![26, -40, 44, 2], ![28, -41, 43, 1],
          ![28, -22, 52, 1], ![44, -44, 40, 2], ![33, -31, 48, 1], ![32, -47, 39, 1],
          ![10, -5, 58, 1], ![15, -29, 50, 1], ![34, -46, 40, 2], ![20, -29, 50, 1],
          ![15, 0, 60, 3], ![32, -52, 36, 4], ![11, -17, 55, 1], ![26, -33, 48, 1],
          ![41, -38, 44, 1], ![25, -29, 50, 1], ![12, -16, 56, 2], ![36, -39, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![52, -42, 40, 1], ![16, -16, 56, 2], ![31, -48, 39, 1], ![20, -30, 50, 1],
          ![21, -30, 50, 1], ![22, -36, 47, 1], ![28, -48, 40, 4], ![17, -26, 52, 1],
          ![43, -42, 42, 1], ![50, -50, 36, 2], ![27, 0, 63, 9], ![26, -43, 43, 1],
          ![22, -26, 52, 1], ![38, -48, 39, 1], ![46, 0, 0, 46], ![22, -21, 54, 1],
          ![20, -35, 48, 1], ![12, -12, 60, 6], ![15, -27, 52, 1], ![18, -27, 52, 1],
          ![26, -42, 44, 1], ![25, -37, 47, 1], ![34, -42, 44, 2], ![21, -22, 54, 1],
          ![28, -33, 49, 1], ![52, -60, 28, 4], ![35, -36, 47, 1], ![17, -32, 50, 1],
          ![18, -6, 60, 3], ![31, -35, 48, 1], ![28, -28, 56, 14], ![23, -36, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 48, 1], ![32, -36, 48, 2], ![57, -19, 57, 19], ![6, -9, 60, 3],
          ![27, -32, 50, 1], ![27, -38, 47, 1], ![24, -40, 48, 8], ![18, -15, 57, 1],
          ![32, -46, 42, 1], ![34, -22, 54, 2], ![24, -26, 53, 1], ![36, -33, 49, 1],
          ![31, -32, 50, 1], ![16, -22, 55, 1], ![48, -36, 48, 6], ![28, -23, 54, 1],
          ![28, -8, 58, 1], ![44, -42, 44, 2], ![31, -42, 45, 1], ![47, 0, 0, 47],
          ![28, -47, 42, 1], ![21, -9, 60, 3], ![12, -16, 58, 2], ![18, -30, 52, 1],
          ![18, -17, 57, 1], ![20, -24, 56, 4], ![18, -28, 53, 1], ![23, -38, 48, 1],
          ![38, -36, 48, 1], ![27, -36, 49, 1], ![28, -42, 46, 2], ![23, -20, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -21, 57, 3], ![40, -44, 44, 2], ![15, -24, 55, 1], ![28, -30, 52, 1],
          ![20, -35, 50, 1], ![49, -56, 35, 7], ![32, -40, 48, 4], ![36, -33, 51, 3],
          ![32, -48, 42, 1], ![24, -36, 50, 2], ![25, -31, 52, 1], ![27, -26, 54, 1],
          ![18, -16, 58, 1], ![15, -25, 55, 1], ![28, -22, 56, 2], ![30, -35, 50, 1],
          ![36, -38, 48, 1], ![32, -14, 58, 2], ![33, -45, 45, 3], ![32, -37, 49, 1],
          ![23, -32, 52, 1], ![23, -38, 49, 1], ![54, -12, 54, 2], ![22, -33, 55, 11],
          ![21, -40, 48, 1], ![48, 0, 0, 48], ![28, -38, 49, 1], ![28, -32, 52, 1],
          ![7, -12, 60, 1], ![23, -42, 47, 1], ![12, -14, 60, 2], ![18, -31, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -33, 52, 1], ![16, -30, 54, 2], ![37, -41, 47, 1], ![28, -28, 54, 1],
          ![30, -30, 54, 3], ![17, -27, 55, 1], ![44, -32, 52, 4], ![50, -50, 40, 1],
          ![24, -41, 48, 1], ![26, -30, 54, 2], ![20, -22, 57, 1], ![54, -45, 45, 9],
          ![11, -20, 58, 1], ![51, -53, 38, 1], ![24, -42, 48, 2], ![22, -38, 50, 1],
          ![26, -27, 55, 1], ![14, -16, 60, 2], ![39, -39, 52, 13], ![27, -38, 50, 1],
          ![26, -48, 44, 1], ![22, -28, 55, 1], ![18, 0, 66, 6], ![14, -21, 58, 1],
          ![33, -56, 38, 1], ![64, -48, 40, 4], ![37, -37, 50, 1], ![32, -38, 50, 1],
          ![20, -31, 54, 1], ![33, -24, 57, 3], ![24, -22, 58, 2], ![20, -29, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 0, 0, 49], ![32, -46, 46, 2], ![23, -21, 58, 1], ![28, -33, 53, 1],
          ![24, -21, 58, 1], ![25, -29, 55, 1], ![24, -20, 60, 4], ![37, -38, 50, 1],
          ![54, -9, 57, 3], ![14, -24, 58, 2], ![16, -30, 55, 1], ![25, -36, 52, 1],
          ![46, -40, 48, 1], ![23, -45, 47, 1], ![24, -44, 48, 2], ![48, -51, 42, 3],
          ![28, -51, 43, 1], ![60, -30, 50, 2], ![15, -26, 57, 1], ![12, -18, 60, 1],
          ![30, -40, 50, 1], ![20, -26, 57, 1], ![42, -46, 46, 2], ![17, -18, 60, 1],
          ![28, -25, 57, 1], ![40, -16, 60, 4], ![21, -21, 60, 3], ![32, -32, 54, 1],
          ![26, -33, 54, 1], ![31, -30, 55, 1], ![20, -20, 60, 2], ![18, -27, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -37, 52, 1], ![30, -24, 60, 6], ![36, -42, 49, 1], ![37, -36, 52, 1],
          ![16, -25, 58, 1], ![23, -36, 53, 1], ![48, -56, 40, 8], ![0, 7, 70, 7],
          ![26, -45, 48, 1], ![30, -30, 56, 2], ![13, -23, 59, 1], ![23, -30, 56, 1],
          ![9, 18, 72, 9], ![27, -32, 55, 1], ![32, -30, 56, 2], ![14, -26, 58, 1],
          ![28, -47, 47, 1], ![36, -34, 54, 2], ![17, -33, 55, 1], ![60, -45, 45, 3],
          ![22, -33, 55, 1], ![31, -32, 55, 1], ![24, -36, 54, 2], ![32, -21, 59, 1],
          ![88, -33, 44, 11], ![40, -20, 60, 4], ![27, -33, 55, 1], ![32, -18, 60, 1],
          ![22, -43, 50, 1], ![31, -25, 58, 1], ![36, -48, 48, 6], ![17, -22, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -36, 54, 1], ![40, -52, 44, 2], ![23, -38, 53, 1], ![25, -36, 54, 1],
          ![23, -40, 52, 1], ![21, -3, 66, 3], ![32, -48, 48, 4], ![55, -32, 52, 1],
          ![16, -28, 58, 1], ![32, -44, 50, 2], ![17, -23, 60, 1], ![21, -28, 58, 1],
          ![18, -17, 62, 1], ![15, -26, 59, 1], ![24, -24, 60, 2], ![22, -37, 54, 1],
          ![51, 0, 0, 51], ![36, -32, 56, 2], ![25, -35, 55, 1], ![22, -41, 52, 1],
          ![22, -31, 57, 1], ![31, -52, 45, 1], ![16, -20, 62, 2], ![24, -39, 54, 3],
          ![20, -24, 60, 1], ![64, -64, 32, 8], ![17, -27, 59, 1], ![28, -48, 48, 1],
          ![32, -37, 54, 1], ![25, -45, 50, 1], ![36, -54, 44, 2], ![38, -26, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -25, 60, 1], ![32, -24, 60, 2], ![63, -21, 63, 21], ![23, -42, 52, 1],
          ![25, -42, 52, 1], ![35, -35, 55, 1], ![28, -28, 60, 4], ![30, -57, 42, 1],
          ![31, -38, 54, 1], ![30, -30, 60, 6], ![46, -32, 55, 1], ![18, -35, 56, 1],
          ![22, -37, 55, 1], ![23, -35, 56, 1], ![22, -36, 56, 2], ![18, -31, 58, 1],
          ![24, -41, 53, 1], ![26, -36, 56, 2], ![17, -21, 62, 1], ![22, -43, 52, 1],
          ![30, -6, 66, 3], ![27, -43, 52, 1], ![50, -30, 56, 2], ![27, -12, 64, 1],
          ![16, -27, 60, 1], ![52, 0, 0, 52], ![35, -32, 57, 1], ![48, -21, 60, 3],
          ![35, -24, 60, 1], ![33, -35, 56, 1], ![34, -12, 64, 2], ![26, -47, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -25, 61, 1], ![34, -56, 44, 2], ![48, -38, 53, 1], ![26, -27, 60, 1],
          ![32, -47, 50, 1], ![27, -27, 60, 1], ![24, -36, 60, 12], ![46, -45, 50, 1],
          ![43, -42, 52, 1], ![42, -42, 56, 14], ![28, -18, 63, 1], ![38, -35, 56, 1],
          ![22, -41, 54, 1], ![27, -45, 54, 9], ![24, -34, 58, 2], ![14, -21, 63, 1],
          ![22, -31, 59, 1], ![24, -42, 54, 2], ![41, -37, 55, 1], ![20, -29, 60, 1],
          ![28, -33, 58, 1], ![7, -8, 67, 1], ![30, -42, 54, 2], ![40, -55, 45, 1],
          ![33, -30, 60, 3], ![28, -32, 60, 4], ![31, -33, 58, 1], ![38, -51, 48, 1],
          ![22, -42, 54, 1], ![22, -32, 59, 1], ![34, -52, 48, 2], ![24, -15, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -30, 60, 1], ![22, -4, 68, 2], ![26, -32, 59, 1], ![53, 0, 0, 53],
          ![30, -49, 50, 1], ![13, -23, 63, 1], ![32, -32, 64, 16], ![20, -35, 58, 1],
          ![18, -23, 63, 1], ![22, -36, 58, 2], ![51, -33, 57, 3], ![32, -46, 52, 1],
          ![26, -35, 58, 1], ![35, -36, 57, 1], ![32, -50, 50, 2], ![28, -43, 54, 1],
          ![30, -37, 57, 1], ![18, 0, 72, 6], ![41, -27, 60, 1], ![32, -57, 45, 1],
          ![26, -50, 50, 1], ![33, -21, 63, 1], ![30, -44, 54, 2], ![23, -40, 56, 1],
          ![24, -36, 58, 1], ![56, -44, 52, 4], ![27, -38, 57, 1], ![21, -32, 60, 1],
          ![30, -45, 54, 3], ![15, -25, 63, 1], ![40, -30, 60, 2], ![30, -26, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -30, 60, 1], ![16, -24, 64, 2], ![24, -46, 53, 1], ![45, -30, 60, 3],
          ![14, -14, 70, 7], ![13, -23, 64, 1], ![32, -60, 44, 4], ![22, -28, 62, 1],
          ![18, -23, 64, 1], ![66, -22, 66, 22], ![28, -30, 61, 1], ![40, -47, 52, 1],
          ![38, -33, 59, 1], ![46, -40, 55, 1], ![54, 0, 0, 54], ![27, -28, 62, 1],
          ![28, -53, 49, 1], ![36, -60, 44, 2], ![24, -26, 63, 1], ![36, -23, 63, 1],
          ![21, -38, 58, 1], ![39, -15, 66, 3], ![26, -30, 62, 2], ![26, -38, 58, 1],
          ![36, -32, 60, 1], ![56, -64, 40, 8], ![27, -36, 59, 1], ![32, -52, 50, 1],
          ![12, -3, 70, 1], ![51, -60, 43, 1], ![52, -64, 40, 2], ![25, -46, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -18, 66, 3], ![24, -26, 64, 2], ![31, -23, 64, 1], ![32, -11, 67, 1],
          ![22, -37, 59, 1], ![21, -35, 60, 1], ![12, -4, 72, 4], ![33, -36, 60, 3],
          ![51, -50, 50, 1], ![60, -48, 50, 2], ![35, -36, 59, 1], ![56, -42, 56, 7],
          ![26, -45, 55, 1], ![26, -28, 63, 1], ![36, -30, 62, 2], ![30, -45, 55, 1],
          ![30, -35, 60, 1], ![60, -52, 48, 2], ![15, -15, 69, 3], ![21, -40, 58, 1],
          ![25, -26, 64, 1], ![23, -42, 57, 1], ![42, -34, 60, 2], ![39, -56, 48, 1],
          ![27, -26, 64, 1], ![96, -36, 48, 12], ![21, -27, 64, 1], ![22, -27, 64, 1],
          ![23, -32, 62, 1], ![16, -30, 63, 1], ![28, -22, 66, 2], ![32, -31, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -51, 52, 1], ![48, -42, 56, 2], ![46, -60, 45, 1], ![22, -37, 60, 1],
          ![42, -48, 54, 3], ![35, -51, 52, 1], ![48, -44, 56, 4], ![28, -41, 58, 1],
          ![33, -48, 54, 1], ![40, -60, 46, 2], ![41, -37, 59, 1], ![54, -51, 51, 3],
          ![28, -35, 61, 1], ![31, -27, 64, 1], ![16, -30, 64, 2], ![46, -62, 44, 1],
          ![24, -31, 63, 1], ![52, -56, 48, 2], ![31, -47, 55, 1], ![32, -47, 55, 1],
          ![35, -32, 62, 1], ![47, -36, 59, 1], ![18, -30, 66, 6], ![16, -27, 65, 1],
          ![41, -48, 54, 1], ![44, -68, 40, 4], ![40, -50, 53, 1], ![38, -45, 56, 1],
          ![28, -51, 53, 1], ![24, -18, 69, 3], ![64, -42, 54, 2], ![62, -42, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -52, 52, 1], ![40, -42, 58, 2], ![33, -31, 63, 1], ![45, -40, 58, 1],
          ![18, -35, 62, 1], ![27, -41, 59, 1], ![56, 0, 0, 56], ![18, -33, 63, 1],
          ![51, -36, 60, 3], ![24, -44, 58, 2], ![33, 0, 77, 11], ![42, -57, 49, 1],
          ![28, -35, 62, 1], ![40, -30, 63, 1], ![24, -32, 64, 2], ![54, -63, 45, 9],
          ![22, -23, 67, 1], ![20, -22, 68, 2], ![25, -49, 55, 1], ![20, -36, 62, 1],
          ![22, -36, 62, 1], ![69, -23, 69, 23], ![46, -46, 56, 2], ![34, -34, 68, 17],
          ![25, -20, 68, 1], ![44, -48, 56, 4], ![63, -39, 57, 3], ![21, -32, 64, 1],
          ![22, -32, 64, 1], ![51, -50, 53, 1], ![62, -56, 48, 2], ![40, -41, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -31, 64, 1], ![12, -18, 72, 6], ![49, -41, 58, 1], ![30, -29, 65, 1],
          ![26, -39, 65, 13], ![21, -35, 63, 1], ![48, -48, 56, 4], ![26, -45, 58, 1],
          ![18, -33, 64, 1], ![42, -70, 40, 2], ![31, -43, 59, 1], ![28, -55, 52, 1],
          ![90, -33, 51, 3], ![21, 0, 77, 7], ![24, -24, 68, 2], ![16, -17, 70, 1],
          ![30, -35, 63, 1], ![20, -30, 66, 2], ![23, -40, 61, 1], ![57, 0, 0, 57],
          ![26, -42, 60, 1], ![23, -36, 63, 1], ![46, -30, 64, 2], ![35, -20, 68, 1],
          ![24, -46, 58, 1], ![0, 8, 80, 8], ![15, -27, 67, 1], ![32, -42, 60, 1],
          ![58, -48, 54, 1], ![27, -48, 57, 1], ![48, -30, 66, 6], ![33, -46, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -56, 52, 1], ![36, -34, 64, 2], ![26, -32, 65, 1], ![22, -43, 60, 1],
          ![50, -49, 55, 1], ![45, -48, 57, 3], ![68, -68, 40, 4], ![33, -50, 56, 1],
          ![70, -55, 48, 1], ![30, -54, 54, 2], ![27, -52, 55, 1], ![22, -33, 65, 1],
          ![11, -20, 70, 1], ![45, -45, 58, 1], ![32, -44, 60, 2], ![14, -26, 68, 1],
          ![72, -72, 36, 9], ![34, -44, 60, 2], ![38, -36, 63, 1], ![30, -57, 52, 1],
          ![42, -42, 60, 1], ![37, -43, 60, 1], ![28, -32, 66, 2], ![30, -33, 66, 3],
          ![25, -36, 64, 1], ![48, -72, 40, 4], ![43, -40, 61, 1], ![32, -33, 65, 1],
          ![26, -48, 58, 1], ![32, -46, 59, 1], ![28, -52, 56, 2], ![31, -48, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -26, 68, 1], ![58, 0, 0, 58], ![33, -51, 57, 3], ![32, -36, 64, 1],
          ![50, -56, 52, 1], ![27, -41, 62, 1], ![24, -20, 72, 4], ![20, -35, 65, 1],
          ![35, -28, 70, 7], ![42, -18, 72, 6], ![27, -47, 59, 1], ![48, -50, 56, 1],
          ![26, -35, 65, 1], ![31, -47, 59, 1], ![52, -50, 56, 2], ![23, -28, 68, 1],
          ![37, -36, 64, 1], ![44, -24, 68, 2], ![35, -41, 62, 1], ![23, -42, 62, 1],
          ![30, -18, 72, 3], ![26, -40, 63, 1], ![46, -40, 62, 2], ![26, -38, 64, 1],
          ![28, -28, 68, 1], ![28, -48, 60, 4], ![30, -40, 63, 1], ![24, -36, 66, 3],
          ![15, -24, 70, 1], ![40, -54, 55, 1], ![56, -46, 58, 2], ![16, -27, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -31, 67, 1], ![16, -20, 72, 2], ![23, -32, 67, 1], ![31, -50, 58, 1],
          ![22, -43, 62, 1], ![31, -55, 55, 1], ![72, -24, 72, 24], ![28, -41, 63, 1],
          ![28, -45, 61, 1], ![22, -36, 66, 2], ![27, -47, 60, 1], ![52, -43, 60, 1],
          ![32, -43, 62, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Witnesses :
    Fin 44 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block043Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146_checked :
    ∀ b : Fin 44,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Block043_checked

/-- The checked finite certificate for representative 146. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative146_checked

/-- Escalation code for representative 147. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 4)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 147. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 1, 1], ![2, 0, 2, 2], ![2, -1, 3, 1], ![3, 0, 3, 3], ![4, -4, 2, 1],
          ![2, 3, 5, 1], ![4, 0, 4, 4], ![1, 0, 6, 1], ![2, -1, 6, 1], ![4, -2, 6, 2],
          ![2, 3, 7, 1], ![3, -1, 7, 1], ![2, -2, 7, 1], ![-1, 5, 8, 1], ![6, 0, 6, 6],
          ![4, -4, 7, 1], ![5, -6, 6, 1], ![8, -8, 4, 2], ![4, 3, 9, 1], ![7, 0, 7, 7],
          ![4, -2, 9, 1], ![6, -3, 9, 3], ![4, 6, 10, 2], ![5, -6, 8, 1], ![2, -2, 10, 1],
          ![8, 0, 8, 8], ![4, 11, 7, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 147. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Block000_checked

/-- The checked finite certificate for representative 147. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative147_checked

/-- Escalation code for representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 5)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 1, 1, 1], ![0, 2, 2, 2], ![3, -3, 1, 1], ![0, 3, 3, 3], ![2, -3, 3, 1],
          ![1, 0, 5, 1], ![0, 4, 4, 4], ![3, -4, 4, 1], ![2, -3, 5, 1], ![6, -6, 2, 2],
          ![5, -4, 5, 1], ![10, -7, 1, 1], ![6, -5, 5, 1], ![5, -7, 4, 1], ![0, 6, 6, 6],
          ![6, -3, 7, 1], ![6, -7, 5, 1], ![4, -6, 6, 2], ![1, 0, 9, 1], ![0, 7, 7, 7],
          ![8, -7, 6, 1], ![9, -9, 3, 3], ![2, 0, 10, 2], ![10, -9, 5, 1], ![5, 0, 10, 1],
          ![0, 8, 8, 8], ![5, -5, 9, 1], ![7, -2, 10, 1], ![8, -13, 2, 1], ![6, 2, 11, 1],
          ![6, -8, 8, 2], ![6, -5, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 9, 9, 9], ![4, -6, 10, 2], ![5, -4, 11, 1], ![8, -12, 6, 1], ![6, -7, 10, 1],
          ![3, -3, 12, 1], ![12, -12, 4, 4], ![6, -9, 9, 3], ![8, -3, 12, 1],
          ![10, -8, 10, 2], ![5, -9, 10, 1], ![2, -3, 13, 1], ![10, -9, 10, 1],
          ![8, -8, 11, 1], ![20, -14, 2, 2], ![10, -10, 10, 1], ![0, 11, 11, 11],
          ![12, -10, 10, 2], ![3, 0, 15, 3], ![8, -8, 12, 1], ![3, -4, 14, 1],
          ![5, 0, 15, 1], ![10, -14, 8, 2], ![6, -11, 11, 1], ![12, -12, 10, 1],
          ![0, 12, 12, 12], ![7, -13, 10, 1], ![12, -4, 14, 1], ![12, -13, 10, 1],
          ![12, -8, 13, 1], ![12, -6, 14, 2], ![10, -7, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -13, 11, 1], ![12, -14, 10, 2], ![3, 1, 17, 1], ![0, 13, 13, 13],
          ![9, -12, 12, 3], ![10, -14, 11, 1], ![8, -12, 12, 4], ![6, -10, 14, 1],
          ![19, -10, 12, 1], ![2, 0, 18, 2], ![13, -17, 9, 1], ![6, -9, 15, 3],
          ![18, -7, 14, 1], ![7, -13, 13, 1], ![0, 14, 14, 14], ![6, -8, 16, 1],
          ![8, -12, 14, 1], ![16, -14, 12, 2], ![13, -7, 16, 1], ![13, -12, 14, 1],
          ![12, -5, 17, 1], ![17, -13, 13, 1], ![18, -18, 6, 6], ![14, -5, 17, 1],
          ![20, -10, 14, 1], ![4, 0, 20, 4], ![12, -12, 15, 1], ![6, -11, 16, 1],
          ![8, -9, 17, 1], ![15, -12, 15, 3], ![20, -18, 10, 2], ![10, -15, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -12, 16, 1], ![10, 0, 20, 2], ![10, -14, 15, 1], ![13, -12, 16, 1],
          ![16, -15, 14, 1], ![14, -10, 17, 1], ![0, 16, 16, 16], ![10, -15, 15, 1],
          ![30, -21, 3, 3], ![10, -10, 18, 2], ![17, -10, 17, 1], ![16, -13, 16, 1],
          ![16, -15, 15, 1], ![3, -3, 21, 1], ![14, -4, 20, 2], ![18, -15, 15, 3],
          ![6, -7, 20, 1], ![16, -26, 4, 2], ![6, -10, 19, 1], ![0, 17, 17, 17],
          ![7, -8, 20, 1], ![21, -21, 7, 7], ![12, 4, 22, 2], ![12, -19, 14, 1],
          ![12, -8, 20, 1], ![12, -16, 16, 4], ![15, -21, 12, 3], ![10, -17, 16, 1],
          ![6, -10, 20, 1], ![17, -18, 15, 1], ![12, -10, 20, 2], ![10, -19, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -20, 14, 1], ![0, 18, 18, 18], ![5, -9, 21, 1], ![15, -10, 20, 1],
          ![10, -9, 21, 1], ![22, -18, 15, 1], ![8, -12, 20, 4], ![11, -12, 20, 1],
          ![12, -12, 20, 1], ![10, -8, 22, 2], ![15, -19, 16, 1], ![6, -11, 21, 1],
          ![18, -9, 21, 3], ![7, -9, 22, 1], ![16, -24, 12, 2], ![18, -22, 14, 1],
          ![0, 19, 19, 19], ![12, -14, 20, 2], ![13, -19, 17, 1], ![18, -21, 15, 3],
          ![20, -9, 21, 1], ![17, -19, 17, 1], ![6, -6, 24, 2], ![14, -10, 22, 1],
          ![10, -17, 19, 1], ![24, -24, 8, 8], ![15, -15, 20, 1], ![16, -15, 20, 1],
          ![16, -13, 21, 1], ![5, -4, 25, 1], ![12, -18, 18, 6], ![18, -13, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -10, 22, 1], ![16, -6, 24, 2], ![11, -13, 22, 1], ![12, -17, 20, 1],
          ![10, -5, 25, 1], ![3, 0, 27, 3], ![20, -16, 20, 4], ![16, -13, 22, 1],
          ![12, -14, 22, 1], ![10, -18, 20, 2], ![23, -13, 21, 1], ![11, -10, 24, 1],
          ![25, -22, 16, 1], ![25, -15, 20, 1], ![4, -6, 26, 2], ![14, -15, 22, 1],
          ![0, 21, 21, 21], ![20, -18, 20, 2], ![15, -19, 20, 1], ![8, -12, 24, 1],
          ![10, -12, 24, 1], ![6, -10, 25, 1], ![16, -16, 22, 2], ![24, -21, 18, 3],
          ![20, -19, 20, 1], ![40, -28, 4, 4], ![18, -18, 21, 1], ![10, -19, 21, 1],
          ![11, -8, 26, 1], ![5, -9, 26, 1], ![20, -20, 20, 2], ![10, -9, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -18, 22, 1], ![0, 22, 22, 22], ![27, -27, 9, 9], ![16, -18, 22, 1],
          ![18, -7, 26, 1], ![7, -13, 25, 1], ![24, -20, 20, 4], ![6, -11, 26, 1],
          ![16, -22, 20, 1], ![6, 0, 30, 6], ![11, -21, 21, 1], ![8, -9, 27, 1],
          ![16, -21, 21, 1], ![17, -13, 25, 1], ![16, -16, 24, 2], ![14, -20, 22, 1],
          ![13, -12, 26, 1], ![6, -8, 28, 2], ![11, -15, 25, 1], ![0, 23, 23, 23],
          ![30, -27, 15, 3], ![13, -13, 26, 1], ![10, 0, 30, 2], ![14, -21, 21, 7],
          ![18, -17, 24, 1], ![20, -28, 16, 4], ![13, -23, 21, 1], ![15, 0, 30, 3],
          ![18, -13, 26, 1], ![5, -7, 29, 1], ![12, -22, 22, 2], ![12, -17, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -13, 27, 1], ![24, -24, 20, 2], ![21, -13, 26, 1], ![20, -25, 20, 1],
          ![6, -5, 30, 1], ![22, -10, 27, 1], ![0, 24, 24, 24], ![11, -20, 24, 1],
          ![25, -12, 26, 1], ![14, -26, 20, 2], ![17, -18, 25, 1], ![22, -19, 24, 1],
          ![10, -17, 26, 1], ![15, -15, 27, 3], ![24, -8, 28, 2], ![14, -15, 27, 1],
          ![12, -13, 28, 1], ![24, -26, 20, 2], ![22, -18, 25, 1], ![11, -18, 26, 1],
          ![13, -18, 26, 1], ![5, -9, 30, 1], ![24, -16, 26, 2], ![13, -22, 24, 1],
          ![21, -6, 30, 3], ![24, -12, 28, 4], ![13, -12, 29, 1], ![17, -28, 20, 1],
          ![10, -10, 30, 1], ![21, -20, 25, 1], ![20, -14, 28, 2], ![24, -39, 6, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -27, 21, 1], ![16, -26, 22, 2], ![13, -18, 27, 1], ![16, -10, 30, 1],
          ![20, -35, 14, 1], ![13, -14, 29, 1], ![24, -28, 20, 4], ![11, -12, 30, 1],
          ![13, -24, 24, 1], ![6, 2, 34, 2], ![18, 6, 33, 3], ![20, -10, 30, 1],
          ![16, -21, 26, 1], ![15, -15, 29, 1], ![0, 26, 26, 26], ![6, -11, 31, 1],
          ![12, -18, 28, 1], ![18, -24, 24, 6], ![7, 0, 35, 7], ![15, -22, 26, 1],
          ![17, -18, 28, 1], ![8, -12, 31, 1], ![20, -28, 22, 2], ![10, -17, 29, 1],
          ![20, -22, 26, 1], ![16, -24, 24, 8], ![15, -17, 29, 1], ![8, -13, 31, 1],
          ![18, -15, 30, 3], ![17, -29, 22, 1], ![12, -20, 28, 2], ![16, -25, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -4, 34, 1], ![38, -20, 24, 2], ![33, -33, 11, 11], ![0, 27, 27, 27],
          ![15, -24, 26, 1], ![37, -25, 22, 1], ![4, 0, 36, 4], ![12, -17, 30, 1],
          ![20, -24, 26, 1], ![26, -34, 18, 2], ![17, -19, 29, 1], ![8, -13, 32, 1],
          ![18, -23, 27, 1], ![25, -27, 24, 1], ![12, -18, 30, 6], ![28, -23, 26, 1],
          ![25, -24, 26, 1], ![36, -14, 28, 2], ![13, -24, 27, 1], ![12, -14, 32, 1],
          ![13, -14, 32, 1], ![15, -12, 33, 3], ![14, -26, 26, 2], ![33, -22, 26, 1],
          ![12, -23, 28, 1], ![0, 28, 28, 28], ![17, -23, 28, 1], ![14, -25, 27, 1],
          ![10, -10, 34, 1], ![27, -19, 29, 1], ![12, -16, 32, 2], ![15, -20, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 18, 3], ![16, -24, 28, 2], ![18, -22, 29, 1], ![20, -30, 24, 1],
          ![21, -30, 24, 1], ![15, -29, 25, 1], ![32, -28, 24, 4], ![18, -21, 30, 3],
          ![10, -9, 35, 1], ![26, -14, 32, 2], ![27, -23, 28, 1], ![20, -10, 34, 1],
          ![15, -12, 34, 1], ![10, -10, 35, 1], ![26, -24, 28, 2], ![13, -18, 32, 1],
          ![0, 29, 29, 29], ![24, -10, 34, 2], ![9, -9, 36, 3], ![8, -14, 34, 1],
          ![18, -18, 32, 1], ![27, -15, 32, 1], ![34, -26, 26, 2], ![12, -23, 30, 1],
          ![16, -21, 31, 1], ![36, -36, 12, 12], ![15, -25, 29, 1], ![18, -19, 32, 1],
          ![18, -14, 34, 1], ![21, -36, 21, 1], ![28, -10, 34, 2], ![14, -20, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -13, 35, 1], ![40, -20, 28, 2], ![18, -22, 31, 1], ![6, -11, 36, 1],
          ![18, -27, 27, 9], ![10, -14, 35, 1], ![8, 0, 40, 8], ![26, -25, 29, 1],
          ![17, -28, 28, 1], ![24, -24, 30, 2], ![15, -25, 30, 1], ![24, -9, 36, 3],
          ![10, -15, 35, 1], ![15, -27, 29, 1], ![12, -22, 32, 2], ![18, -17, 34, 1],
          ![8, -13, 36, 1], ![16, -18, 34, 2], ![33, -24, 29, 1], ![31, -18, 32, 1],
          ![21, -28, 28, 7], ![20, -24, 31, 1], ![30, -24, 30, 6], ![10, -14, 36, 1],
          ![20, -12, 36, 1], ![40, -36, 20, 4], ![17, -10, 37, 1], ![12, -17, 35, 1],
          ![28, -23, 31, 1], ![15, -27, 30, 3], ![20, -30, 28, 2], ![18, -33, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 31, 31, 31], ![16, -24, 32, 2], ![17, -29, 29, 1], ![17, -24, 32, 1],
          ![18, -24, 32, 1], ![13, -13, 37, 1], ![20, 0, 40, 4], ![10, -7, 39, 1],
          ![6, -9, 39, 3], ![20, -28, 30, 2], ![33, -27, 29, 1], ![14, -25, 32, 1],
          ![22, -28, 30, 1], ![27, -29, 29, 1], ![26, -24, 32, 2], ![30, -27, 30, 3],
          ![8, -9, 39, 1], ![32, -30, 28, 2], ![15, -29, 30, 1], ![15, -22, 34, 1],
          ![20, -29, 30, 1], ![39, -39, 13, 13], ![28, -20, 34, 2], ![12, -13, 38, 1],
          ![16, -18, 36, 1], ![0, 32, 32, 32], ![24, -24, 33, 3], ![14, -21, 35, 7],
          ![36, -33, 26, 1], ![17, -13, 38, 1], ![20, -30, 30, 2], ![21, -30, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -33, 28, 1], ![60, -42, 6, 6], ![8, -12, 39, 1], ![23, -18, 36, 1],
          ![25, -30, 30, 1], ![13, -12, 39, 1], ![20, -20, 36, 4], ![18, -24, 34, 1],
          ![28, -22, 34, 1], ![34, -20, 34, 2], ![25, -42, 21, 1], ![11, -10, 40, 1],
          ![30, -30, 30, 3], ![18, -18, 37, 1], ![32, -26, 32, 2], ![16, -25, 34, 1],
          ![12, -19, 37, 1], ![32, -30, 30, 2], ![13, -14, 39, 1], ![0, 33, 33, 33],
          ![26, -28, 32, 1], ![26, -22, 35, 1], ![6, -6, 42, 2], ![13, -22, 36, 1],
          ![15, -22, 36, 1], ![28, -8, 40, 4], ![25, -25, 34, 1], ![12, -18, 38, 1],
          ![16, -15, 39, 1], ![23, -19, 37, 1], ![36, -30, 30, 6], ![17, -30, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -30, 32, 1], ![12, -14, 40, 2], ![37, -39, 24, 1], ![18, -23, 36, 1],
          ![18, -27, 34, 1], ![9, 0, 45, 9], ![32, -52, 8, 4], ![22, -18, 38, 1],
          ![15, -14, 40, 1], ![12, -20, 38, 2], ![23, -23, 36, 1], ![10, -15, 40, 1],
          ![8, -9, 42, 1], ![13, -12, 41, 1], ![0, 34, 34, 34], ![25, -34, 30, 1],
          ![24, -24, 36, 3], ![14, -16, 40, 2], ![11, -13, 41, 1], ![27, -18, 38, 1],
          ![18, -8, 42, 1], ![21, -11, 41, 1], ![42, -42, 14, 14], ![9, -12, 42, 3],
          ![30, -25, 35, 1], ![24, 8, 44, 4], ![21, -23, 37, 1], ![12, -17, 40, 1],
          ![22, -29, 34, 1], ![13, -24, 37, 1], ![24, -38, 28, 2], ![20, -37, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -38, 28, 1], ![24, -16, 40, 2], ![15, 0, 45, 3], ![16, -30, 34, 1],
          ![37, -30, 32, 1], ![23, -13, 41, 1], ![24, -32, 32, 8], ![12, -23, 38, 1],
          ![26, -33, 32, 1], ![30, -42, 24, 6], ![19, -25, 37, 1], ![10, -19, 40, 1],
          ![26, -30, 34, 1], ![15, -19, 40, 1], ![20, -34, 32, 2], ![10, -17, 41, 1],
          ![23, -34, 32, 1], ![12, -20, 40, 2], ![13, -22, 39, 1], ![16, -28, 36, 1],
          ![18, -33, 33, 3], ![18, -22, 39, 1], ![34, -36, 30, 2], ![14, -15, 42, 1],
          ![28, -27, 36, 1], ![24, -20, 40, 4], ![19, -35, 32, 1], ![36, -36, 30, 3],
          ![6, -10, 44, 1], ![35, -28, 35, 7], ![20, -38, 30, 2], ![42, -39, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -19, 41, 1], ![32, -40, 28, 2], ![15, -19, 41, 1], ![15, -10, 44, 1],
          ![22, -15, 42, 1], ![13, -24, 39, 1], ![0, 36, 36, 36], ![26, -20, 40, 1],
          ![16, -22, 40, 1], ![10, -18, 42, 2], ![21, -28, 37, 1], ![30, -37, 31, 1],
          ![28, -17, 41, 1], ![21, -39, 30, 3], ![30, -20, 40, 2], ![22, -22, 40, 1],
          ![12, -23, 40, 1], ![20, -18, 42, 2], ![11, -21, 41, 1], ![20, -25, 39, 1],
          ![22, -33, 33, 11], ![28, -28, 37, 1], ![44, -36, 30, 2], ![21, -18, 42, 1],
          ![36, -12, 42, 3], ![16, -24, 40, 8], ![21, -21, 41, 1], ![17, -28, 38, 1],
          ![20, -39, 31, 1], ![17, -30, 37, 1], ![22, -24, 40, 2], ![36, -39, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -15, 44, 1], ![24, -24, 40, 2], ![27, -23, 40, 1], ![0, 37, 37, 37],
          ![23, -32, 36, 1], ![13, -23, 41, 1], ![20, -16, 44, 4], ![20, -27, 39, 1],
          ![18, -23, 41, 1], ![30, -38, 32, 2], ![36, -24, 39, 3], ![28, -32, 36, 1],
          ![26, -46, 26, 1], ![21, -15, 44, 1], ![12, -22, 42, 2], ![30, -32, 36, 1],
          ![10, -17, 44, 1], ![36, -18, 42, 6], ![30, -34, 35, 1], ![26, -33, 36, 1],
          ![28, -27, 39, 1], ![37, -24, 39, 1], ![14, -18, 44, 2], ![26, -35, 35, 1],
          ![70, -49, 7, 7], ![32, -48, 24, 4], ![17, -27, 40, 1], ![18, -29, 39, 1],
          ![30, -21, 42, 3], ![21, -27, 40, 1], ![36, -44, 28, 2], ![28, -37, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -43, 28, 1], ![0, 38, 38, 38], ![13, -19, 44, 1], ![24, -39, 33, 3],
          ![16, -13, 46, 1], ![17, -19, 44, 1], ![24, -28, 40, 4], ![18, -24, 42, 1],
          ![28, -29, 39, 1], ![26, -38, 34, 2], ![17, -10, 47, 1], ![42, -33, 35, 1],
          ![15, -20, 44, 1], ![18, -34, 37, 1], ![36, -42, 30, 6], ![14, -25, 42, 1],
          ![18, -27, 41, 1], ![40, -18, 42, 2], ![19, -25, 42, 1], ![21, -36, 36, 1],
          ![22, -39, 34, 1], ![9, 3, 51, 3], ![34, -38, 34, 2], ![22, -33, 38, 1],
          ![10, -19, 45, 1], ![12, -12, 48, 4], ![16, -28, 41, 1], ![16, -30, 40, 1],
          ![40, -37, 34, 1], ![21, -28, 41, 1], ![28, -20, 44, 2], ![42, -35, 35, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 39, 39, 39], ![20, -34, 38, 2], ![13, -7, 49, 1], ![20, -22, 44, 1],
          ![26, -30, 40, 1], ![15, -29, 41, 1], ![48, -48, 16, 16], ![27, -36, 36, 9],
          ![23, -22, 44, 1], ![30, -30, 40, 2], ![21, -20, 45, 1], ![36, -36, 36, 1],
          ![18, -18, 46, 1], ![25, -29, 41, 1], ![32, -30, 40, 2], ![10, -19, 46, 1],
          ![16, -28, 42, 1], ![32, -26, 42, 2], ![30, -42, 33, 3], ![17, -32, 40, 1],
          ![18, -24, 44, 1], ![21, -40, 35, 1], ![10, -8, 50, 2], ![20, -19, 46, 1],
          ![31, -38, 36, 1], ![24, -36, 36, 12], ![41, -30, 39, 1], ![20, -39, 36, 1],
          ![18, -29, 42, 1], ![22, -22, 45, 1], ![36, -26, 42, 2], ![22, -29, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 44, 1], ![38, -20, 44, 2], ![11, -21, 46, 1], ![30, -39, 36, 1],
          ![18, -30, 42, 3], ![26, -38, 37, 1], ![32, -12, 48, 4], ![17, -30, 42, 1],
          ![19, -30, 42, 1], ![22, -26, 44, 2], ![20, -32, 41, 1], ![57, -30, 36, 3],
          ![13, -22, 46, 1], ![20, -24, 45, 1], ![24, -34, 40, 2], ![18, -22, 46, 1],
          ![22, -39, 37, 1], ![20, -10, 50, 2], ![15, -27, 44, 1], ![18, -27, 44, 1],
          ![16, -25, 45, 1], ![25, -24, 45, 1], ![6, 0, 54, 6], ![16, -23, 46, 1],
          ![12, -12, 50, 1], ![40, -32, 40, 8], ![35, -49, 28, 7], ![27, -38, 38, 1],
          ![26, -33, 41, 1], ![39, -51, 27, 3], ![32, -26, 44, 2], ![28, -33, 41, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 41, 41, 41], ![24, -28, 44, 2], ![21, -15, 49, 1], ![32, -38, 38, 1],
          ![47, -24, 42, 1], ![11, 0, 55, 11], ![20, -36, 40, 4], ![25, -42, 36, 1],
          ![18, -27, 45, 9], ![46, -26, 42, 2], ![17, -27, 45, 1], ![20, -9, 51, 1],
          ![18, -33, 42, 1], ![21, -33, 42, 1], ![22, -20, 48, 2], ![54, -21, 42, 3],
          ![12, -3, 53, 1], ![50, -44, 32, 2], ![13, -12, 51, 1], ![36, -35, 40, 1],
          ![36, -21, 46, 1], ![51, -51, 17, 17], ![50, -30, 40, 2], ![21, -30, 44, 1],
          ![12, -19, 49, 1], ![8, -12, 52, 4], ![21, -39, 39, 3], ![23, -34, 42, 1],
          ![25, -30, 44, 1], ![21, -36, 41, 1], ![28, -30, 44, 2], ![12, -17, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -34, 42, 1], ![0, 42, 42, 42], ![46, -42, 35, 1], ![14, -25, 47, 1],
          ![20, -27, 46, 1], ![23, -19, 49, 1], ![40, -36, 40, 4], ![22, -35, 42, 1],
          ![12, -18, 50, 1], ![30, -38, 40, 2], ![25, -40, 39, 1], ![26, -43, 37, 1],
          ![18, -24, 48, 3], ![25, -37, 41, 1], ![16, -24, 48, 2], ![38, -33, 42, 1],
          ![21, -28, 46, 1], ![20, -24, 48, 2], ![25, -39, 40, 1], ![24, -36, 42, 3],
          ![30, -37, 41, 1], ![13, -22, 49, 1], ![12, -20, 50, 2], ![26, -28, 46, 1],
          ![28, -32, 44, 1], ![32, -32, 44, 4], ![33, -37, 41, 1], ![28, -28, 46, 1],
          ![15, -20, 50, 1], ![30, -30, 45, 1], ![48, -42, 36, 6], ![22, -43, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -40, 40, 1], ![40, -38, 40, 2], ![13, -18, 51, 1], ![0, 43, 43, 43],
          ![26, -46, 36, 1], ![39, -21, 48, 3], ![80, -56, 8, 8], ![26, -39, 39, 13],
          ![33, -28, 46, 1], ![36, -36, 42, 2], ![13, -24, 49, 1], ![25, -20, 50, 1],
          ![12, -13, 53, 1], ![43, -43, 37, 1], ![20, -38, 42, 2], ![21, -38, 42, 1],
          ![39, -36, 42, 3], ![22, -16, 52, 2], ![17, -33, 45, 1], ![28, -13, 52, 1],
          ![22, -33, 45, 1], ![15, -25, 49, 1], ![10, -18, 52, 2], ![36, -15, 51, 3],
          ![32, -34, 44, 1], ![40, -40, 40, 4], ![21, -25, 49, 1], ![11, -18, 52, 1],
          ![42, -21, 49, 7], ![17, -30, 47, 1], ![20, -18, 52, 2], ![26, -22, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -21, 51, 1], ![22, -36, 44, 2], ![51, -39, 39, 3], ![25, -32, 46, 1],
          ![15, -24, 50, 1], ![13, -19, 52, 1], ![0, 44, 44, 44], ![31, -48, 36, 1],
          ![20, -24, 50, 1], ![54, -54, 18, 18], ![36, -28, 47, 1], ![22, -43, 40, 1],
          ![22, -40, 42, 1], ![21, -35, 45, 1], ![32, -36, 44, 2], ![16, -25, 50, 1],
          ![20, -37, 44, 1], ![36, -14, 52, 2], ![23, -27, 49, 1], ![33, -32, 46, 1],
          ![42, -15, 51, 3], ![25, -27, 49, 1], ![14, -26, 50, 2], ![38, -39, 42, 1],
          ![20, -34, 46, 1], ![48, -40, 40, 8], ![25, -25, 50, 1], ![60, -30, 42, 3],
          ![25, -34, 46, 1], ![33, -42, 41, 1], ![12, -22, 52, 2], ![30, -44, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -27, 49, 1], ![32, -44, 40, 2], ![20, -24, 51, 1], ![42, -49, 35, 7],
          ![18, -29, 49, 1], ![52, -28, 45, 1], ![12, 0, 60, 12], ![22, -29, 49, 1],
          ![30, 3, 56, 1], ![22, -42, 42, 2], ![25, -24, 51, 1], ![26, -45, 40, 1],
          ![26, -37, 45, 1], ![36, -36, 45, 3], ![16, -18, 54, 2], ![27, -48, 38, 1],
          ![18, -23, 52, 1], ![32, -42, 42, 2], ![22, -34, 47, 1], ![21, -36, 46, 1],
          ![10, -12, 56, 1], ![35, -25, 50, 1], ![34, -26, 50, 2], ![26, -36, 46, 1],
          ![18, -33, 48, 3], ![32, -32, 48, 4], ![33, -39, 44, 1], ![21, -40, 44, 1],
          ![28, -43, 42, 1], ![15, -29, 50, 1], ![28, -40, 44, 2], ![24, -27, 51, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -33, 47, 1], ![26, -24, 52, 2], ![23, -37, 46, 1], ![14, -25, 52, 1],
          ![11, -20, 54, 1], ![25, -29, 50, 1], ![12, -16, 56, 4], ![28, -37, 46, 1],
          ![12, -23, 53, 1], ![22, -30, 50, 2], ![45, -36, 45, 9], ![20, -30, 50, 1],
          ![21, -30, 50, 1], ![41, -25, 50, 1], ![0, 46, 46, 46], ![21, -38, 46, 1],
          ![23, -38, 46, 1], ![60, -54, 30, 6], ![26, -46, 41, 1], ![42, -39, 44, 1],
          ![30, -27, 51, 1], ![25, -40, 45, 1], ![26, -26, 52, 2], ![26, -20, 54, 1],
          ![26, -13, 56, 1], ![20, 0, 60, 4], ![28, -28, 51, 1], ![41, -36, 46, 1],
          ![30, -45, 42, 3], ![35, -29, 50, 1], ![28, -42, 42, 14], ![30, -42, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -25, 52, 1], ![36, -34, 48, 2], ![57, -57, 19, 19], ![24, -36, 48, 3],
          ![33, -42, 44, 1], ![22, -34, 49, 1], ![40, -56, 32, 8], ![18, -28, 52, 1],
          ![11, -18, 56, 1], ![26, -46, 42, 2], ![41, -46, 41, 1], ![16, -18, 56, 1],
          ![23, -28, 52, 1], ![39, -45, 42, 1], ![30, 0, 60, 6], ![38, -42, 44, 1],
          ![17, -24, 54, 1], ![36, -26, 52, 2], ![21, -35, 49, 1], ![0, 47, 47, 47],
          ![31, -32, 50, 1], ![30, -42, 45, 3], ![10, -14, 58, 2], ![22, -39, 47, 1],
          ![22, -15, 57, 1], ![24, -44, 44, 4], ![15, -25, 54, 1], ![28, -44, 44, 1],
          ![28, -39, 47, 1], ![22, -22, 55, 1], ![24, -34, 50, 2], ![17, -30, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -36, 48, 3], ![16, -26, 54, 2], ![17, -28, 53, 1], ![28, -18, 56, 1],
          ![48, -37, 46, 1], ![7, 0, 63, 7], ![48, -48, 40, 4], ![48, -45, 42, 3],
          ![16, -21, 56, 1], ![42, -26, 52, 2], ![18, -18, 57, 1], ![18, -33, 51, 1],
          ![20, -35, 50, 1], ![41, -38, 47, 1], ![40, -50, 40, 2], ![45, -30, 50, 1],
          ![33, -48, 42, 1], ![12, -10, 60, 2], ![42, -30, 51, 3], ![18, -19, 57, 1],
          ![20, -27, 54, 1], ![53, -34, 47, 1], ![44, -20, 54, 2], ![33, -44, 44, 11],
          ![26, -21, 56, 1], ![0, 48, 48, 48], ![32, -28, 53, 1], ![23, -22, 56, 1],
          ![26, -43, 46, 1], ![25, -34, 51, 1], ![22, -40, 48, 2], ![25, -22, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -45, 44, 1], ![50, -24, 52, 2], ![25, -45, 45, 1], ![26, -25, 55, 1],
          ![30, -45, 45, 3], ![30, -34, 51, 1], ![28, -52, 40, 4], ![15, -24, 56, 1],
          ![36, -33, 51, 1], ![34, -36, 50, 2], ![17, -29, 54, 1], ![90, -63, 9, 9],
          ![26, -37, 50, 1], ![27, -37, 50, 1], ![44, -38, 48, 2], ![30, -44, 46, 1],
          ![28, -39, 49, 1], ![20, -34, 52, 2], ![13, 0, 65, 13], ![25, -24, 56, 1],
          ![18, -34, 52, 1], ![21, -36, 51, 1], ![30, -30, 54, 6], ![22, -38, 50, 1],
          ![20, -30, 54, 1], ![48, -16, 56, 4], ![21, -40, 49, 1], ![27, -38, 50, 1],
          ![26, -15, 59, 1], ![51, -30, 51, 3], ![28, -30, 54, 2], ![26, -30, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 49, 49, 49], ![24, -26, 56, 2], ![17, -33, 53, 1], ![20, -37, 51, 1],
          ![22, -33, 53, 1], ![17, -24, 57, 1], ![48, -52, 40, 4], ![30, -30, 54, 1],
          ![48, -39, 48, 3], ![44, -36, 50, 2], ![15, -27, 56, 1], ![18, -27, 56, 1],
          ![26, -46, 46, 1], ![33, -44, 47, 1], ![22, -36, 52, 2], ![48, -45, 45, 3],
          ![31, -46, 46, 1], ![26, -36, 52, 2], ![21, -38, 51, 1], ![12, -17, 60, 1],
          ![23, -32, 54, 1], ![21, -30, 55, 1], ![10, -18, 60, 2], ![18, -28, 56, 1],
          ![30, -29, 55, 1], ![48, -32, 52, 4], ![9, -9, 63, 3], ![28, -32, 54, 1],
          ![23, -28, 56, 1], ![41, -36, 51, 1], ![26, -44, 48, 2], ![30, -32, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -37, 51, 1], ![42, -12, 60, 6], ![37, -33, 53, 1], ![42, -49, 44, 1],
          ![41, -46, 46, 1], ![25, -49, 45, 1], ![48, -24, 56, 8], ![56, -49, 42, 7],
          ![36, -40, 50, 1], ![26, -24, 58, 2], ![45, -40, 49, 1], ![6, -5, 64, 1],
          ![54, -45, 45, 9], ![17, -32, 55, 1], ![34, -56, 40, 2], ![32, -19, 59, 1],
          ![42, -35, 52, 1], ![20, -20, 60, 2], ![13, -17, 61, 1], ![18, -21, 60, 3],
          ![22, -42, 50, 1], ![45, -54, 41, 1], ![42, -40, 50, 2], ![18, -17, 61, 1],
          ![22, -33, 55, 11], ![40, -28, 56, 4], ![21, -13, 62, 1], ![31, -42, 50, 1],
          ![33, -38, 52, 1], ![23, -39, 52, 1], ![48, -78, 12, 6], ![26, -35, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -27, 56, 1], ![40, -54, 42, 2], ![33, -44, 49, 1], ![36, -38, 52, 1],
          ![22, -43, 50, 1], ![18, -30, 57, 3], ![32, -52, 44, 4], ![37, -42, 50, 1],
          ![32, -39, 52, 1], ![26, -36, 54, 2], ![22, -38, 53, 1], ![20, -32, 56, 1],
          ![22, -40, 52, 1], ![17, -30, 57, 1], ![32, -20, 60, 2], ![27, -40, 52, 1],
          ![0, 51, 51, 51], ![40, -70, 28, 2], ![36, -48, 47, 1], ![47, -54, 42, 1],
          ![36, -35, 54, 1], ![30, -42, 51, 1], ![26, -28, 58, 2], ![21, -24, 60, 3],
          ![18, -33, 56, 1], ![48, -56, 40, 8], ![25, -37, 54, 1], ![22, -13, 63, 1],
          ![26, -35, 55, 1], ![32, -52, 45, 1], ![22, -24, 60, 2], ![18, -18, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -32, 56, 1], ![26, -48, 48, 2], ![63, -63, 21, 21], ![42, -39, 52, 1],
          ![18, -27, 59, 1], ![25, -45, 50, 1], ![12, 4, 68, 4], ![39, -40, 52, 1],
          ![32, -54, 44, 1], ![36, 12, 66, 6], ![31, -45, 50, 1], ![39, -10, 62, 1],
          ![26, -21, 61, 1], ![27, -53, 45, 1], ![40, -20, 60, 2], ![36, -43, 51, 1],
          ![42, -49, 47, 1], ![32, -42, 52, 2], ![33, -47, 49, 1], ![18, -23, 61, 1],
          ![36, -57, 42, 3], ![35, -47, 49, 1], ![30, -30, 58, 2], ![30, -27, 59, 1],
          ![26, -37, 55, 1], ![0, 52, 52, 52], ![23, -23, 61, 1], ![36, -24, 60, 3],
          ![26, -33, 57, 1], ![17, -18, 63, 1], ![12, -22, 62, 2], ![28, -33, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -29, 59, 1], ![24, -36, 56, 2], ![17, -27, 60, 1], ![21, -36, 56, 1],
          ![27, -20, 62, 1], ![22, -34, 57, 1], ![36, -48, 48, 12], ![26, -40, 54, 1],
          ![48, -54, 44, 1], ![14, 0, 70, 14], ![33, -33, 57, 1], ![36, -43, 52, 1],
          ![23, -44, 52, 1], ![45, -63, 36, 9], ![30, -44, 52, 2], ![31, -36, 56, 1],
          ![38, -43, 52, 1], ![34, -36, 56, 2], ![19, -35, 57, 1], ![22, -35, 57, 1],
          ![62, -54, 42, 1], ![53, -58, 41, 1], ![16, -24, 62, 2], ![6, -11, 66, 1],
          ![30, -51, 48, 3], ![40, -56, 44, 4], ![27, -43, 53, 1], ![30, -37, 56, 1],
          ![38, -49, 49, 1], ![38, -22, 61, 1], ![20, -34, 58, 2], ![18, -30, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -43, 53, 1], ![40, -44, 52, 2], ![21, -40, 55, 1], ![0, 53, 53, 53],
          ![26, -38, 56, 1], ![20, -32, 59, 1], ![32, -48, 48, 16], ![14, -25, 62, 1],
          ![16, -30, 60, 1], ![30, -34, 58, 2], ![51, -54, 45, 3], ![31, -38, 56, 1],
          ![30, -49, 50, 1], ![16, -28, 61, 1], ![16, -26, 62, 2], ![25, -30, 60, 1],
          ![20, -39, 56, 1], ![36, -30, 60, 6], ![25, -39, 56, 1], ![35, -42, 54, 1],
          ![48, -39, 54, 1], ![28, -48, 51, 1], ![34, -58, 44, 2], ![22, -23, 63, 1],
          ![30, -39, 56, 1], ![24, -40, 56, 4], ![15, -29, 61, 1], ![31, -30, 60, 1],
          ![30, -57, 45, 3], ![33, -27, 61, 1], ![32, -50, 50, 2], ![46, -36, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -42, 54, 1], ![16, -8, 68, 2], ![22, -42, 55, 1], ![48, -60, 42, 3],
          ![70, -63, 35, 7], ![28, -52, 49, 1], ![76, -40, 48, 4], ![27, -44, 54, 1],
          ![28, -44, 54, 1], ![66, -66, 22, 22], ![41, -48, 51, 1], ![20, -19, 65, 1],
          ![27, -32, 60, 1], ![33, -38, 57, 1], ![0, 54, 54, 54], ![20, -35, 59, 1],
          ![21, -28, 62, 1], ![30, -48, 52, 2], ![27, -39, 57, 1], ![22, -33, 60, 1],
          ![26, -35, 59, 1], ![15, -27, 63, 3], ![74, -50, 44, 2], ![26, -45, 54, 1],
          ![40, -49, 51, 1], ![8, 0, 72, 8], ![17, -29, 62, 1], ![13, -24, 64, 1],
          ![41, -30, 60, 1], ![39, -25, 62, 1], ![24, -34, 60, 2], ![38, -48, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -30, 60, 3], ![40, -48, 52, 2], ![35, -45, 54, 1], ![28, -42, 56, 1],
          ![25, -34, 60, 1], ![27, -29, 62, 1], ![52, -68, 36, 4], ![30, -27, 63, 3],
          ![19, -30, 62, 1], ![34, -38, 58, 2], ![48, -52, 49, 1], ![35, 0, 70, 7],
          ![30, -34, 60, 1], ![17, -28, 63, 1], ![16, -26, 64, 2], ![26, -18, 66, 1],
          ![12, -23, 65, 1], ![36, -46, 54, 2], ![66, -54, 45, 3], ![28, -43, 56, 1],
          ![42, -52, 50, 1], ![26, -22, 65, 1], ![50, -54, 48, 2], ![26, -33, 61, 1],
          ![30, -45, 55, 1], ![24, -36, 60, 12], ![33, -43, 56, 1], ![40, -42, 56, 1],
          ![30, -47, 54, 1], ![28, -52, 51, 1], ![56, -46, 52, 2], ![37, -50, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -43, 56, 1], ![50, -48, 52, 2], ![35, -55, 49, 1], ![20, -27, 64, 1],
          ![33, -36, 60, 3], ![33, -33, 61, 1], ![72, -28, 56, 4], ![30, -54, 50, 1],
          ![36, -35, 60, 1], ![26, -48, 54, 2], ![25, -27, 64, 1], ![36, -36, 60, 3],
          ![22, -39, 59, 1], ![21, -25, 65, 1], ![24, -28, 64, 2], ![38, -24, 64, 1],
          ![26, -43, 57, 1], ![26, -28, 64, 2], ![21, -33, 62, 1], ![40, -54, 50, 1],
          ![18, -23, 66, 1], ![31, -43, 57, 1], ![30, -24, 66, 6], ![26, -47, 55, 1],
          ![48, -42, 56, 1], ![28, -52, 52, 4], ![31, -21, 66, 1], ![18, -29, 64, 1],
          ![22, -38, 60, 1], ![45, -57, 48, 3], ![66, -44, 52, 2], ![18, -34, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -38, 60, 1], ![24, -46, 56, 2], ![28, -44, 57, 1], ![38, -43, 57, 1],
          ![26, -46, 56, 1], ![21, -27, 65, 1], ![0, 56, 56, 56], ![48, -47, 54, 1],
          ![18, -33, 63, 3], ![34, -46, 56, 2], ![55, -44, 55, 11], ![20, -39, 60, 1],
          ![20, -37, 61, 1], ![23, -37, 61, 1], ![28, -50, 54, 2], ![54, -27, 63, 9],
          ![36, -46, 56, 1], ![20, -20, 68, 2], ![27, -45, 57, 1], ![22, -33, 63, 1],
          ![37, -38, 60, 1], ![69, -69, 23, 23], ![54, -38, 58, 2], ![34, -51, 51, 17],
          ![30, -47, 56, 1], ![24, -32, 64, 4], ![21, -27, 66, 3], ![21, -40, 60, 1],
          ![41, -46, 56, 1], ![25, -42, 59, 1], ![30, -40, 60, 2], ![36, -23, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -54, 52, 1], ![48, -72, 36, 6], ![30, -42, 59, 1], ![32, -33, 63, 1],
          ![39, -52, 52, 13], ![39, -45, 57, 1], ![32, -48, 56, 4], ![26, -48, 56, 1],
          ![28, -48, 56, 1], ![36, -44, 58, 2], ![33, -38, 61, 1], ![20, -39, 61, 1],
          ![54, -66, 42, 3], ![35, -35, 63, 7], ![40, -60, 48, 2], ![40, -37, 61, 1],
          ![16, -28, 66, 1], ![42, -60, 48, 2], ![26, -30, 65, 1], ![0, 57, 57, 57],
          ![44, -45, 57, 1], ![61, -55, 49, 1], ![30, -58, 50, 2], ![30, -27, 66, 1],
          ![33, -52, 54, 1], ![64, -56, 48, 8], ![30, -30, 65, 1], ![30, -49, 56, 1],
          ![22, -42, 60, 1], ![15, -29, 66, 1], ![36, -42, 60, 6], ![26, -38, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -46, 56, 1], ![20, -18, 70, 2], ![45, -37, 61, 1], ![23, -34, 64, 1],
          ![44, -35, 62, 1], ![39, -57, 51, 3], ![52, -28, 64, 4], ![42, -73, 38, 1],
          ![27, -34, 64, 1], ![54, -46, 56, 2], ![47, -53, 53, 1], ![40, -49, 56, 1],
          ![22, -39, 62, 1], ![51, -33, 62, 1], ![40, -20, 68, 2], ![37, -42, 60, 1],
          ![54, -63, 45, 9], ![30, -24, 68, 2], ![16, -28, 67, 1], ![30, -45, 59, 1],
          ![33, -34, 64, 1], ![32, -52, 55, 1], ![20, -20, 70, 2], ![60, -27, 63, 3],
          ![56, -46, 56, 1], ![52, -48, 56, 4], ![36, -52, 55, 1], ![30, -35, 64, 1],
          ![22, -40, 62, 1], ![22, -38, 63, 1], ![26, -36, 64, 2], ![27, -40, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -29, 67, 1], ![0, 58, 58, 58], ![51, -57, 51, 3], ![22, -29, 67, 1],
          ![38, -54, 54, 1], ![17, -24, 69, 1], ![48, -20, 68, 4], ![18, -32, 66, 1],
          ![49, -14, 70, 7], ![18, -18, 72, 6], ![18, -18, 71, 1], ![50, -49, 56, 1],
          ![42, -54, 54, 1], ![23, -43, 61, 1], ![16, -28, 68, 2], ![30, -55, 54, 1],
          ![26, -45, 60, 1], ![36, -36, 64, 2], ![21, -35, 65, 1], ![30, -45, 60, 1],
          ![42, -30, 66, 3], ![25, -35, 65, 1], ![54, -30, 64, 2], ![35, -52, 56, 1],
          ![30, -37, 64, 1], ![68, -52, 52, 4], ![30, -54, 55, 1], ![30, -51, 57, 3],
          ![26, -33, 66, 1], ![13, -9, 74, 1], ![24, -46, 60, 2], ![28, -33, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -52, 56, 1], ![32, -42, 62, 2], ![32, -24, 69, 1], ![11, -10, 74, 1],
          ![58, -52, 54, 1], ![31, -33, 66, 1], ![72, -72, 24, 24], ![40, -47, 59, 1],
          ![44, -40, 62, 1], ![30, -50, 58, 2], ![15, -27, 69, 1], ![18, -27, 69, 1],
          ![38, -32, 66, 1], ![45, -45, 60, 3], ![36, -38, 64, 2], ![56, -91, 14, 7],
          ![0, 59, 59, 59], ![36, -28, 68, 2], ![27, -39, 64, 1], ![26, -47, 60, 1],
          ![26, -37, 65, 1], ![27, -37, 65, 1], ![42, -72, 42, 2], ![30, -57, 54, 1],
          ![48, -45, 60, 3], ![56, -20, 68, 4], ![35, -57, 54, 1], ![110, -77, 11, 11],
          ![53, -58, 52, 1], ![50, -42, 61, 1], ![28, -40, 64, 2], ![48, -39, 63, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -40, 64, 1], ![24, -26, 70, 2], ![26, -46, 61, 1], ![21, -36, 66, 1],
          ![28, -53, 57, 1], ![17, -29, 69, 1], ![80, -40, 56, 4], ![26, -36, 66, 1],
          ![33, -44, 62, 1], ![36, -44, 62, 2], ![15, -12, 75, 3], ![26, -39, 65, 13],
          ![50, -69, 45, 1], ![31, -25, 70, 1], ![12, -22, 72, 2], ![22, -43, 63, 1],
          ![20, -39, 65, 1], ![36, -54, 54, 18], ![27, -45, 62, 1], ![10, -7, 76, 1],
          ![48, -57, 54, 1], ![25, -37, 66, 1], ![20, -28, 70, 2], ![22, -35, 67, 1],
          ![30, -39, 65, 1], ![16, 0, 80, 16], ![33, -47, 61, 1], ![17, -28, 70, 1],
          ![54, -39, 63, 3], ![35, -47, 61, 1], ![52, -50, 58, 2], ![22, -28, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -42, 64, 1], ![34, -56, 56, 2], ![25, -40, 65, 1], ![57, -30, 66, 3],
          ![48, -43, 62, 1], ![39, -45, 62, 1], ![48, -48, 60, 4], ![27, -28, 70, 1],
          ![28, -38, 66, 1], ![30, -50, 60, 2], ![42, 14, 77, 7], ![41, -36, 66, 1],
          ![30, -50, 60, 1], ![51, -47, 60, 1], ![48, -18, 72, 6], ![38, -37, 66, 1],
          ![40, -39, 65, 1], ![20, -30, 70, 2], ![37, -55, 57, 1], ![36, -50, 60, 1],
          ![20, -27, 71, 1], ![33, -39, 66, 3], ![30, -54, 58, 2], ![35, -60, 54, 1],
          ![20, -30, 70, 1], ![24, -44, 64, 4], ![28, -32, 69, 1], ![40, -50, 60, 1],
          ![12, -19, 74, 1], ![53, -33, 66, 1], ![36, -34, 68, 2], ![26, -30, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -51, 60, 3], ![16, -26, 72, 2], ![22, -42, 65, 1], ![37, -28, 70, 1],
          ![27, -44, 64, 1], ![21, -38, 67, 1], ![32, -36, 68, 4], ![30, -15, 75, 3],
          ![28, -48, 62, 1], ![66, -48, 58, 2], ![57, -47, 60, 1], ![33, -44, 64, 1],
          ![46, -50, 60, 1], ![18, -34, 69, 1], ![62, -36, 64, 2], ![38, -58, 56, 1],
          ![0, 61, 61, 61], ![42, -56, 56, 14], ![9, 0, 81, 9], ![22, -43, 65, 1],
          ![41, -58, 56, 1], ![27, -43, 65, 1], ![40, -48, 62, 2], ![52, -43, 63, 1],
          ![30, -45, 64, 1], ![60, -48, 60, 12], ![27, -49, 62, 1], ![32, -43, 65, 1],
          ![66, -55, 55, 11], ![21, -35, 69, 1], ![20, -28, 72, 2], ![13, -22, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -22, 74, 1], ![40, -24, 72, 2], ![17, -33, 70, 1], ![16, -28, 72, 1],
          ![48, -39, 66, 3], ![25, -44, 65, 1], ![80, -72, 40, 8], ![38, -49, 62, 1],
          ![28, -42, 66, 1], ![34, -20, 74, 2], ![27, -33, 70, 1], ![36, -42, 66, 3],
          ![30, -55, 59, 1], ![32, -48, 63, 1], ![24, -34, 70, 2], ![33, -42, 66, 1],
          ![32, -50, 62, 1], ![56, -46, 62, 2], ![28, -52, 61, 1], ![35, -42, 66, 1],
          ![32, -33, 70, 1], ![33, -52, 61, 1], ![30, -54, 60, 6], ![26, -45, 65, 1],
          ![13, -24, 74, 1], ![40, -60, 56, 4], ![55, -37, 66, 1], ![30, -47, 64, 1],
          ![20, -37, 69, 1], ![69, -39, 63, 3], ![36, -66, 52, 2], ![17, -30, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -30, 72, 1], ![0, 62, 62, 62], ![35, -47, 64, 1], ![38, -59, 57, 1],
          ![36, -45, 65, 1], ![15, -25, 74, 1], ![32, -48, 64, 4], ![42, -32, 70, 1],
          ![33, -30, 72, 3], ![34, -58, 58, 2], ![21, -25, 74, 1], ![36, -61, 56, 1],
          ![42, -35, 70, 7], ![31, -55, 60, 1], ![34, -48, 64, 2], ![75, -66, 48, 3],
          ![28, -33, 71, 1], ![36, -48, 64, 2], ![44, -40, 67, 1], ![30, -17, 76, 1],
          ![35, -44, 66, 1], ![41, -53, 61, 1], ![26, -26, 74, 2], ![38, -22, 74, 1],
          ![40, -55, 60, 1], ![40, 0, 80, 8], ![75, -45, 60, 3], ![26, -47, 65, 1],
          ![28, -43, 67, 1], ![23, -39, 69, 1], ![20, -14, 78, 2], ![40, -37, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -47, 65, 1], ![12, -18, 78, 6], ![30, -34, 71, 1], ![36, -33, 71, 1],
          ![26, -37, 70, 1], ![27, -37, 70, 1], ![40, -56, 60, 4], ![28, -53, 62, 1],
          ![32, -39, 69, 1], ![66, -54, 58, 2], ![33, -53, 62, 1], ![18, -33, 72, 1],
          ![42, -45, 66, 3], ![21, -40, 69, 1], ![28, -50, 64, 2], ![28, -27, 74, 1],
          ![31, -46, 66, 1], ![44, -56, 60, 2], ![32, -48, 65, 1], ![0, 63, 63, 63],
          ![38, -57, 57, 19], ![21, -36, 71, 1], ![54, -58, 58, 2], ![36, -37, 70, 1],
          ![35, -50, 64, 1], ![52, -48, 64, 4], ![37, -48, 65, 1], ![28, -54, 62, 1],
          ![22, -34, 72, 1], ![21, -23, 76, 1], ![60, -54, 60, 6], ![28, -47, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -22, 76, 1], ![16, -18, 78, 2], ![50, -54, 61, 1], ![32, -45, 67, 1],
          ![38, -54, 62, 1], ![45, -57, 60, 3], ![64, -60, 56, 4], ![46, -43, 67, 1],
          ![36, -33, 72, 1], ![30, -58, 60, 2], ![19, -35, 72, 1], ![22, -35, 72, 1],
          ![21, -30, 74, 1], ![36, -36, 71, 1], ![30, -44, 68, 2], ![37, -58, 60, 1],
          ![24, -36, 72, 3], ![40, -58, 60, 2], ![17, 0, 85, 17], ![25, -40, 70, 1],
          ![26, -40, 70, 1], ![21, -38, 71, 1], ![78, -78, 26, 26], ![30, -36, 72, 3],
          ![28, -52, 64, 1], ![56, -40, 68, 4], ![33, -42, 69, 1], ![33, -52, 64, 1],
          ![38, -34, 72, 1], ![41, -60, 59, 1], ![24, -26, 76, 2], ![38, -48, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -59, 60, 1], ![32, -36, 72, 2], ![18, -30, 75, 3], ![20, -29, 75, 1],
          ![44, -55, 62, 1], ![38, -42, 69, 1], ![0, 64, 64, 64], ![18, -32, 74, 1],
          ![20, -32, 74, 1], ![48, -48, 66, 6], ![13, -24, 77, 1], ![36, -30, 74, 1],
          ![43, -48, 66, 1], ![55, -77, 44, 11], ![28, -42, 70, 14], ![53, -54, 62, 1],
          ![40, -40, 70, 1], ![72, -66, 52, 2], ![21, -30, 75, 1], ![45, -52, 64, 1],
          ![72, -63, 54, 9], ![28, -48, 67, 1], ![34, -26, 76, 2], ![35, -60, 60, 1],
          ![36, -60, 60, 1], ![40, -60, 60, 4], ![33, -48, 67, 1], ![60, -57, 60, 3],
          ![46, -67, 55, 1], ![32, -52, 65, 1], ![42, -60, 60, 2], ![23, -28, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -54, 64, 1], ![44, -66, 56, 2], ![36, -52, 65, 1], ![56, -63, 57, 1],
          ![26, -28, 76, 1], ![25, -45, 69, 1], ![120, -84, 12, 12], ![22, -34, 74, 1],
          ![28, -49, 67, 1], ![16, -24, 78, 2], ![31, -45, 69, 1], ![22, -39, 72, 1],
          ![38, -32, 74, 1], ![54, -54, 63, 3], ![46, -36, 72, 2], ![33, -58, 62, 1],
          ![28, -39, 72, 1], ![50, -60, 60, 2], ![47, -65, 57, 1], ![43, -54, 64, 1],
          ![38, -58, 62, 1], ![35, -28, 77, 7], ![26, -24, 78, 2], ![51, -60, 60, 1],
          ![30, -57, 63, 3], ![40, -40, 72, 8], ![25, -42, 71, 1], ![30, -15, 80, 1],
          ![22, -40, 72, 1], ![72, -60, 57, 1], ![36, -48, 68, 2], ![33, -24, 78, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -55, 64, 1], ![56, -44, 68, 2], ![41, -55, 64, 1], ![36, -62, 60, 1],
          ![35, -52, 66, 1], ![37, -50, 67, 1], ![68, -40, 68, 4], ![38, -34, 74, 1],
          ![47, -42, 70, 1], ![50, -84, 42, 2], ![15, -27, 78, 3], ![28, -47, 69, 1],
          ![26, -43, 71, 1], ![31, -61, 61, 1], ![22, -20, 80, 2], ![18, -29, 77, 1],
          ![40, -44, 70, 1], ![60, -60, 60, 6], ![13, -13, 82, 1], ![51, -58, 62, 1],
          ![18, -32, 76, 1], ![33, -53, 66, 1], ![36, -36, 74, 2], ![36, -45, 70, 1],
          ![30, -55, 65, 1], ![64, -52, 64, 4], ![37, -63, 60, 1], ![50, -55, 64, 1],
          ![30, -27, 78, 3], ![25, -44, 71, 1], ![32, -50, 68, 2], ![30, -37, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -44, 70, 1], ![24, -38, 74, 2], ![41, -53, 66, 1], ![33, -54, 66, 3],
          ![42, -60, 62, 1], ![41, -55, 65, 1], ![64, -60, 60, 4], ![30, -54, 66, 1],
          ![40, -57, 64, 1], ![26, -28, 78, 2], ![35, -37, 74, 1], ![35, -54, 66, 1],
          ![22, -28, 78, 1], ![45, -47, 69, 1], ![0, 66, 66, 66], ![26, -47, 70, 1],
          ![56, -84, 42, 7], ![52, -56, 64, 2], ![45, -62, 61, 1], ![28, -43, 72, 1],
          ![32, -49, 69, 1], ![81, -81, 27, 27], ![52, -44, 70, 2], ![22, -39, 74, 1],
          ![48, -47, 69, 1], ![12, -12, 84, 4], ![33, -43, 72, 1], ![36, -63, 61, 1],
          ![28, -39, 74, 1], ![65, -52, 65, 13], ![26, -44, 72, 2], ![30, -34, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![48, -54, 66, 3], ![30, -44, 72, 2], ![26, -46, 71, 1], ![72, -88, 38, 1],
          ![27, -44, 72, 1], ![30, -50, 69, 1], ![56, -16, 80, 8], ![54, -21, 78, 3],
          ![21, -40, 74, 1], ![50, -50, 68, 2], ![33, -59, 64, 1], ![33, -44, 72, 1],
          ![43, -32, 76, 1], ![22, -38, 75, 1], ![24, -36, 76, 2], ![30, -40, 74, 1],
          ![37, -28, 78, 1], ![32, -30, 78, 2], ![21, -39, 75, 3], ![21, -36, 76, 1],
          ![28, -33, 77, 1], ![25, -49, 70, 1], ![46, -38, 74, 2], ![42, -49, 70, 7],
          ![60, -52, 66, 1], ![72, -60, 60, 12], ![18, -34, 77, 1], ![32, -45, 72, 1],
          ![42, -74, 54, 1], ![35, -49, 70, 1], ![34, -60, 64, 2], ![31, -60, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -25, 79, 1], ![38, -60, 64, 2], ![45, -50, 69, 1], ![0, 67, 67, 67],
          ![18, -33, 78, 3], ![37, -38, 75, 1], ![24, -28, 80, 4], ![40, -49, 70, 1],
          ![41, -60, 64, 1], ![74, -78, 48, 2], ![19, -35, 77, 1], ![48, -66, 60, 3],
          ![25, -42, 74, 1], ![33, -48, 71, 1], ![36, -46, 72, 2], ![40, -57, 66, 1],
          ![35, -50, 70, 1], ![36, -54, 68, 2], ![36, -48, 71, 1], ![33, -64, 62, 1],
          ![21, -38, 76, 1], ![43, -57, 66, 1], ![18, 0, 90, 18], ![26, -38, 76, 1],
          ![44, -45, 72, 1], ![64, -104, 16, 8], ![40, -52, 69, 1], ![31, -58, 66, 1],
          ![33, -58, 66, 1], ![33, -63, 63, 3], ![44, -36, 76, 2], ![32, -63, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -37, 76, 1], ![30, -28, 80, 2], ![36, -40, 75, 1], ![38, -69, 59, 1],
          ![32, -33, 78, 1], ![36, -60, 65, 1], ![24, -40, 76, 4], ![45, -50, 70, 1],
          ![24, -27, 81, 3], ![46, -46, 72, 2], ![40, -60, 65, 1], ![48, -73, 56, 1],
          ![33, -62, 64, 1], ![40, -40, 75, 1], ![20, -30, 80, 2], ![48, -63, 63, 3],
          ![43, -42, 74, 1], ![16, -18, 84, 2], ![21, -21, 84, 7], ![32, -52, 70, 1],
          ![44, -65, 62, 1], ![28, -32, 79, 1], ![26, -24, 82, 2], ![21, -30, 80, 1],
          ![36, -52, 70, 1], ![0, 68, 68, 68], ![51, -39, 75, 3], ![56, -67, 60, 1],
          ![38, -48, 72, 1], ![38, -54, 69, 1], ![50, -68, 60, 2], ![14, -25, 82, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -44, 74, 1], ![48, -48, 72, 6], ![25, -45, 74, 1], ![41, -48, 72, 1],
          ![22, -43, 75, 1], ![27, -53, 70, 1], ![28, -32, 80, 4], ![32, -53, 70, 1],
          ![31, -30, 80, 1], ![22, -26, 82, 2], ![31, -55, 69, 1], ![50, -67, 61, 1],
          ![42, -60, 66, 3], ![23, -39, 77, 1], ![54, -36, 76, 2], ![36, -45, 74, 1],
          ![50, -37, 76, 1], ![36, -16, 84, 2], ![37, -62, 65, 1], ![39, -36, 78, 3],
          ![42, -28, 80, 1], ![46, -58, 67, 1], ![42, -22, 82, 2], ![42, -53, 70, 1],
          ![32, -50, 72, 1], ![84, -84, 28, 28], ![33, -52, 71, 1], ![37, -64, 64, 1],
          ![38, -64, 64, 1], ![31, -61, 66, 1], ![18, -24, 84, 6], ![66, -33, 77, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -27, 81, 1], ![60, -50, 70, 2], ![46, -42, 75, 1], ![39, -50, 72, 1],
          ![22, -38, 78, 1], ![33, -45, 75, 3], ![48, 16, 88, 8], ![62, -63, 63, 1],
          ![27, -38, 78, 1], ![42, -46, 74, 2], ![53, -68, 61, 1], ![28, -53, 71, 1],
          ![46, -45, 74, 1], ![40, -72, 59, 1], ![24, -34, 80, 2], ![30, -55, 70, 1],
          ![0, 69, 69, 69], ![44, -58, 68, 2], ![31, -43, 76, 1], ![20, -34, 80, 1],
          ![30, -57, 69, 1], ![33, -57, 69, 1], ![26, -48, 74, 2], ![90, -81, 45, 9],
          ![28, -28, 82, 1], ![48, -76, 56, 4], ![44, -60, 67, 1], ![20, -37, 79, 1],
          ![40, -47, 74, 1], ![20, -32, 81, 1], ![40, -74, 58, 2], ![30, -34, 80, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block060Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -43, 76, 1], ![54, -76, 56, 2], ![39, -39, 78, 3], ![20, -35, 80, 1],
          ![46, -85, 49, 1], ![66, -70, 59, 1], ![48, -32, 80, 4], ![17, -30, 82, 1],
          ![26, -35, 80, 1], ![30, 0, 90, 6], ![45, -64, 65, 1], ![35, -34, 80, 1],
          ![18, -33, 81, 1], ![21, -33, 81, 1], ![32, -60, 68, 2], ![26, -47, 75, 1],
          ![41, -72, 60, 1], ![74, -60, 64, 2], ![33, -32, 81, 1], ![46, -45, 75, 1],
          ![42, -63, 63, 21], ![35, -65, 65, 1], ![46, -26, 82, 2], ![50, -57, 69, 1],
          ![36, -53, 72, 1], ![48, -64, 64, 16], ![31, -57, 70, 1], ![54, -51, 72, 3],
          ![38, -49, 74, 1], ![33, -43, 77, 1], ![24, -46, 76, 2], ![48, -63, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block060_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 60
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block061Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -59, 69, 1], ![52, -66, 64, 2], ![53, -57, 69, 1], ![36, -43, 77, 1],
          ![26, -46, 76, 1], ![41, -57, 70, 1], ![60, -84, 48, 12], ![42, -57, 70, 1],
          ![130, -91, 13, 13], ![38, -50, 74, 2], ![45, -67, 64, 1], ![36, -50, 74, 1],
          ![50, -65, 65, 1], ![39, -69, 63, 3], ![20, -38, 80, 2], ![38, -54, 72, 1],
          ![32, -58, 70, 1], ![52, -60, 68, 2], ![40, -72, 61, 1], ![40, -50, 74, 1],
          ![37, -58, 70, 1], ![47, -49, 74, 1], ![30, -38, 80, 2], ![42, -54, 72, 1],
          ![45, 0, 90, 9], ![40, -68, 64, 4], ![27, -45, 77, 1], ![56, -21, 84, 7],
          ![22, -43, 78, 1], ![33, -47, 76, 1], ![20, -34, 82, 2], ![54, -39, 78, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block061_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 61
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block062Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![66, -77, 55, 11], ![46, -68, 64, 2], ![37, -55, 72, 1], ![30, -27, 84, 1],
          ![32, -43, 78, 1], ![39, -55, 72, 1], ![24, -40, 80, 4], ![22, -34, 82, 1],
          ![40, -49, 75, 1], ![26, -44, 78, 2], ![15, -21, 87, 3], ![28, -52, 74, 1],
          ![30, -52, 74, 1], ![39, -45, 77, 1], ![32, -56, 72, 2], ![18, -23, 86, 1],
          ![33, -48, 76, 1], ![36, -66, 66, 6], ![47, -67, 65, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block062_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code 62
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Witnesses :
    Fin 63 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block056Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block058Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block059Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block060Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block061Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block062Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148_checked :
    ∀ b : Fin 63,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block059_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block060_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block061_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Block062_checked

/-- The checked finite certificate for representative 148. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative148_checked

/-- Escalation code for representative 149. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 6)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 149. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![2, -3, 1, 1], ![3, 0, 0, 3], ![3, 0, 4, 1],
          ![0, 1, 5, 1], ![4, 0, 0, 4], ![2, -2, 5, 1], ![5, -4, 4, 1], ![4, -6, 2, 2],
          ![9, -3, 4, 1], ![2, -3, 6, 1], ![1, -1, 7, 1], ![7, -3, 6, 1], ![6, 0, 0, 6],
          ![5, -3, 7, 1], ![5, -8, 4, 1], ![6, 0, 8, 2], ![0, 1, 9, 1], ![7, 0, 0, 7],
          ![3, -4, 8, 1], ![6, -9, 3, 3], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 149. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Block000_checked

/-- The checked finite certificate for representative 149. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative149_checked

/-- Escalation code for representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![1, 1, 3, 1], ![3, 0, 0, 3], ![2, 0, 4, 1],
          ![5, -3, 3, 1], ![4, 0, 0, 4], ![7, 0, 4, 1], ![4, -4, 4, 1], ![2, 2, 6, 2],
          ![7, -2, 5, 1], ![0, 1, 7, 1], ![4, -3, 6, 1], ![5, 1, 7, 1], ![6, 0, 0, 6],
          ![4, -5, 6, 1], ![4, 1, 8, 1], ![4, 0, 8, 2], ![9, -5, 6, 1], ![7, 0, 0, 7],
          ![6, -7, 6, 1], ![3, 3, 9, 3], ![10, -6, 6, 2], ![2, -3, 9, 1], ![1, 0, 10, 1],
          ![8, 0, 0, 8], ![6, -4, 9, 1], ![4, -5, 9, 1], ![2, -3, 10, 1], ![5, -9, 7, 1],
          ![14, 0, 8, 2], ![10, -9, 7, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![8, -8, 8, 2], ![5, -3, 11, 1], ![12, -2, 10, 1], ![10, -5, 10, 1],
          ![9, -3, 11, 1], ![4, 4, 12, 4], ![6, 0, 12, 3], ![14, -9, 8, 1],
          ![14, -4, 10, 2], ![7, -10, 9, 1], ![6, -7, 11, 1], ![12, -5, 11, 1],
          ![12, -10, 9, 1], ![0, 2, 14, 2], ![6, -10, 10, 1], ![11, 0, 0, 11],
          ![8, -6, 12, 2], ![15, -9, 9, 3], ![0, 5, 15, 1], ![2, -3, 14, 1],
          ![7, -10, 11, 1], ![10, 2, 14, 2], ![7, -12, 10, 1], ![12, -13, 9, 1],
          ![12, 0, 0, 12], ![7, -5, 14, 1], ![2, -3, 15, 1], ![6, -6, 14, 1],
          ![7, -12, 11, 1], ![8, -10, 12, 2], ![12, -5, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -6, 14, 1], ![8, 2, 16, 2], ![9, -13, 11, 1], ![13, 0, 0, 13], ![21, 0, 12, 3],
          ![11, -5, 15, 1], ![8, 0, 16, 4], ![18, -7, 13, 1], ![4, -5, 16, 1],
          ![18, -10, 12, 2], ![7, -8, 15, 1], ![12, -12, 12, 3], ![14, -9, 14, 1],
          ![5, -9, 15, 1], ![14, 0, 0, 14], ![10, -9, 15, 1], ![10, -13, 13, 1],
          ![12, -14, 12, 2], ![11, -7, 16, 1], ![9, -8, 16, 1], ![10, -8, 16, 1],
          ![11, -14, 13, 1], ![6, 6, 18, 6], ![6, -4, 18, 1], ![19, -10, 14, 1],
          ![20, -12, 12, 4], ![7, -12, 15, 1], ![22, -15, 11, 1], ![9, -14, 14, 1],
          ![21, -6, 15, 3], ![4, -6, 18, 2], ![14, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -9, 17, 1], ![2, 0, 20, 2], ![20, -10, 15, 1], ![5, -8, 18, 1],
          ![11, -12, 16, 1], ![9, -5, 19, 1], ![16, 0, 0, 16], ![6, -9, 18, 1],
          ![0, 3, 21, 3], ![12, -8, 18, 2], ![11, -15, 15, 1], ![14, -13, 16, 1],
          ![15, -8, 18, 1], ![7, -8, 19, 1], ![8, -10, 18, 2], ![12, -9, 18, 3],
          ![10, -5, 20, 1], ![4, -6, 20, 2], ![9, -15, 16, 1], ![17, 0, 0, 17],
          ![16, -19, 13, 1], ![7, 7, 21, 7], ![10, -18, 14, 2], ![7, -8, 20, 1],
          ![13, -12, 18, 1], ![28, 0, 16, 4], ![15, 3, 21, 3], ![12, -8, 20, 1],
          ![16, -19, 14, 1], ![1, 1, 23, 1], ![20, -18, 14, 2], ![6, -10, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -14, 18, 1], ![18, 0, 0, 18], ![20, -14, 17, 1], ![17, -20, 14, 1],
          ![10, -18, 16, 1], ![19, -13, 18, 1], ![16, -16, 16, 4], ![20, -13, 18, 1],
          ![16, -10, 20, 1], ![10, -6, 22, 2], ![7, -10, 21, 1], ![12, -12, 20, 1],
          ![12, -15, 18, 3], ![12, -10, 21, 1], ![24, -4, 20, 2], ![22, -8, 20, 1],
          ![19, 0, 0, 19], ![20, -10, 20, 2], ![13, -17, 18, 1], ![12, 3, 24, 3],
          ![10, -14, 20, 1], ![11, -16, 19, 1], ![18, -6, 22, 2], ![10, -18, 18, 1],
          ![15, -14, 20, 1], ![8, 8, 24, 8], ![11, -15, 20, 1], ![29, -20, 14, 1],
          ![6, -9, 23, 1], ![9, -9, 23, 1], ![12, 0, 24, 6], ![14, -19, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -22, 16, 1], ![28, -18, 16, 2], ![12, -18, 19, 1], ![18, -7, 23, 1],
          ![7, -8, 24, 1], ![27, -15, 18, 3], ![28, -8, 20, 4], ![14, -15, 21, 1],
          ![6, -9, 24, 1], ![14, -20, 18, 2], ![27, -22, 15, 1], ![16, -19, 19, 1],
          ![6, -7, 25, 1], ![15, -4, 25, 1], ![12, -14, 22, 2], ![16, -25, 15, 1],
          ![21, 0, 0, 21], ![24, -10, 22, 2], ![7, -5, 26, 1], ![10, -19, 20, 1],
          ![14, -13, 23, 1], ![15, -19, 20, 1], ![24, -20, 18, 2], ![18, -21, 18, 3],
          ![14, -25, 16, 1], ![0, 4, 28, 4], ![15, -18, 21, 1], ![20, -19, 20, 1],
          ![15, -20, 20, 1], ![31, -16, 19, 1], ![12, -20, 20, 2], ![10, -8, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -27, 15, 1], ![22, 0, 0, 22], ![9, 9, 27, 9], ![11, -14, 24, 1],
          ![14, -24, 18, 1], ![11, -12, 25, 1], ![16, -12, 24, 4], ![9, -10, 26, 1],
          ![16, -14, 24, 1], ![30, -18, 18, 6], ![13, -17, 23, 1], ![12, -13, 25, 1],
          ![17, -22, 20, 1], ![21, -27, 16, 1], ![0, 10, 30, 2], ![11, -16, 24, 1],
          ![20, -8, 26, 1], ![4, -6, 28, 2], ![15, -18, 23, 1], ![23, 0, 0, 23],
          ![6, -9, 27, 3], ![12, -22, 21, 1], ![14, -20, 22, 2], ![14, 0, 28, 7],
          ![14, -19, 23, 1], ![20, 4, 28, 4], ![19, -25, 19, 1], ![3, 0, 30, 3],
          ![22, -10, 26, 1], ![19, -19, 23, 1], ![14, -24, 20, 2], ![14, -8, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -5, 29, 1], ![24, -26, 18, 2], ![19, -13, 26, 1], ![12, -17, 25, 1],
          ![12, -15, 26, 1], ![27, -15, 24, 1], ![24, 0, 0, 24], ![15, -28, 18, 1],
          ![20, -29, 17, 1], ![14, -10, 28, 2], ![12, -18, 25, 1], ![12, -20, 24, 1],
          ![14, -20, 24, 1], ![18, -12, 27, 3], ![4, -6, 30, 2], ![26, -15, 25, 1],
          ![13, -12, 28, 1], ![12, -12, 28, 2], ![19, -29, 18, 1], ![10, -13, 28, 1],
          ![16, -17, 26, 1], ![17, -17, 26, 1], ![14, -24, 22, 2], ![10, -18, 26, 1],
          ![12, -15, 27, 3], ![16, -20, 24, 4], ![15, -20, 25, 1], ![20, -23, 23, 1],
          ![14, -14, 28, 1], ![19, -29, 19, 1], ![24, -10, 28, 2], ![6, -9, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -18, 26, 1], ![22, -12, 28, 2], ![19, -24, 23, 1], ![12, -23, 24, 1],
          ![4, 1, 33, 1], ![17, -23, 24, 1], ![16, 4, 32, 4], ![14, -20, 26, 1],
          ![16, -10, 30, 1], ![18, -26, 22, 2], ![15, -27, 21, 3], ![22, -23, 24, 1],
          ![14, -24, 24, 1], ![16, -14, 29, 1], ![26, 0, 0, 26], ![12, -15, 29, 1],
          ![20, -10, 30, 1], ![42, 0, 24, 6], ![35, -21, 21, 7], ![18, -17, 28, 1],
          ![10, -18, 28, 1], ![11, -16, 29, 1], ![22, -10, 30, 2], ![10, -14, 30, 1],
          ![16, -22, 26, 1], ![16, 0, 32, 8], ![7, -12, 31, 1], ![15, -14, 30, 1],
          ![30, -27, 21, 3], ![19, -10, 31, 1], ![36, -14, 26, 2], ![14, -23, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, 0, 34, 1], ![8, -10, 32, 2], ![11, 11, 33, 11], ![27, 0, 0, 27],
          ![14, -13, 31, 1], ![15, -13, 31, 1], ![36, -20, 24, 4], ![26, -22, 26, 1],
          ![21, -32, 20, 1], ![14, -16, 30, 2], ![9, -5, 34, 1], ![24, -19, 28, 1],
          ![12, -17, 30, 1], ![9, -15, 31, 1], ![24, -24, 24, 6], ![16, -17, 30, 1],
          ![14, -15, 31, 1], ![28, -18, 28, 2], ![17, -25, 26, 1], ![12, -18, 30, 1],
          ![13, -22, 28, 1], ![15, -9, 33, 3], ![10, -18, 30, 2], ![10, -14, 32, 1],
          ![16, -6, 34, 1], ![28, 0, 0, 28], ![25, -13, 31, 1], ![15, -14, 32, 1],
          ![12, -17, 31, 1], ![15, -23, 28, 1], ![20, -18, 30, 2], ![16, -17, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -6, 30, 3], ![20, -26, 26, 2], ![7, -7, 35, 1], ![12, -10, 34, 1],
          ![15, -20, 30, 1], ![15, -18, 31, 1], ![24, -28, 24, 4], ![30, -15, 30, 3],
          ![24, -23, 28, 1], ![22, -14, 32, 2], ![19, -18, 31, 1], ![21, -24, 28, 1],
          ![12, -23, 29, 1], ![16, -14, 33, 1], ![18, -16, 32, 2], ![19, -28, 26, 1],
          ![29, 0, 0, 29], ![20, -16, 32, 2], ![27, -9, 33, 3], ![12, -22, 30, 1],
          ![12, -13, 34, 1], ![14, -24, 29, 1], ![22, -28, 26, 2], ![24, -35, 21, 1],
          ![5, -8, 36, 1], ![12, 12, 36, 12], ![17, -13, 34, 1], ![10, -19, 32, 1],
          ![12, -23, 30, 1], ![15, -19, 32, 1], ![12, -8, 36, 2], ![14, -8, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -22, 28, 1], ![38, -20, 28, 2], ![15, -27, 28, 1], ![18, -27, 28, 1],
          ![18, 0, 36, 9], ![16, -22, 31, 1], ![40, -24, 24, 8], ![11, -16, 34, 1],
          ![24, -25, 29, 1], ![14, -24, 30, 2], ![21, -7, 36, 1], ![42, -27, 24, 3],
          ![15, -28, 28, 1], ![15, -23, 31, 1], ![44, -30, 22, 2], ![16, -25, 30, 1],
          ![26, -37, 21, 1], ![18, -28, 28, 2], ![11, -15, 35, 1], ![24, -28, 28, 1],
          ![49, 0, 28, 7], ![15, -15, 35, 1], ![42, -12, 30, 6], ![26, -34, 24, 1],
          ![24, -23, 31, 1], ![8, -12, 36, 4], ![25, -25, 30, 1], ![32, -25, 29, 1],
          ![26, -25, 30, 1], ![21, -30, 27, 3], ![28, -28, 28, 2], ![14, -25, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![20, -18, 34, 2], ![19, -25, 31, 1], ![20, -13, 36, 1],
          ![16, -17, 35, 1], ![17, -17, 35, 1], ![4, 0, 40, 4], ![15, -24, 32, 1],
          ![18, -21, 33, 3], ![40, -20, 30, 2], ![17, -15, 36, 1], ![20, -24, 32, 1],
          ![19, -20, 34, 1], ![19, -15, 36, 1], ![10, -16, 36, 2], ![36, -15, 33, 3],
          ![10, -19, 35, 1], ![22, -24, 32, 2], ![15, -19, 35, 1], ![16, -27, 31, 1],
          ![20, -23, 33, 1], ![13, 13, 39, 13], ![18, -10, 38, 2], ![18, -32, 28, 1],
          ![22, -27, 31, 1], ![32, 0, 0, 32], ![36, -30, 27, 3], ![28, -28, 28, 7],
          ![14, -18, 36, 1], ![15, -28, 31, 1], ![12, -18, 36, 2], ![14, -13, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -17, 36, 1], ![0, 6, 42, 6], ![25, -19, 35, 1], ![11, -14, 38, 1],
          ![21, -30, 30, 1], ![19, -9, 39, 1], ![24, -16, 36, 4], ![31, -44, 18, 1],
          ![16, -14, 38, 1], ![22, -30, 30, 2], ![12, -22, 35, 1], ![12, -20, 36, 1],
          ![18, -30, 30, 3], ![37, -25, 31, 1], ![28, -26, 32, 2], ![6, -10, 40, 1],
          ![21, -24, 34, 1], ![30, -16, 36, 2], ![35, -22, 33, 1], ![33, 0, 0, 33],
          ![14, -25, 34, 1], ![17, -25, 34, 1], ![14, -16, 38, 2], ![18, -27, 33, 1],
          ![17, -32, 30, 1], ![16, -20, 36, 4], ![13, -17, 38, 1], ![20, -29, 32, 1],
          ![7, -12, 40, 1], ![15, -24, 35, 1], ![24, -18, 36, 6], ![17, -22, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -15, 39, 1], ![20, -10, 40, 2], ![19, -28, 33, 1], ![15, -18, 38, 1],
          ![21, -22, 36, 1], ![45, -27, 27, 9], ![8, -12, 40, 4], ![16, -25, 35, 1],
          ![19, -18, 38, 1], ![18, -30, 32, 2], ![19, -23, 36, 1], ![16, -29, 33, 1],
          ![16, -19, 38, 1], ![25, -17, 38, 1], ![34, 0, 0, 34], ![22, -12, 40, 1],
          ![0, 15, 45, 3], ![32, -38, 26, 2], ![11, -15, 40, 1], ![17, -28, 34, 1],
          ![26, -25, 35, 1], ![12, -18, 39, 1], ![14, 14, 42, 14], ![6, -9, 42, 3],
          ![10, -13, 41, 1], ![20, -36, 28, 4], ![25, -33, 31, 1], ![16, -27, 35, 1],
          ![20, -35, 30, 1], ![11, -19, 39, 1], ![14, -16, 40, 2], ![27, -28, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -19, 39, 1], ![26, -24, 36, 2], ![21, -30, 33, 3], ![24, -25, 36, 1],
          ![13, -22, 38, 1], ![35, -24, 35, 1], ![56, 0, 32, 8], ![18, -22, 38, 1],
          ![34, -29, 33, 1], ![30, 6, 42, 6], ![22, -28, 35, 1], ![32, -28, 34, 1],
          ![22, -30, 34, 1], ![18, -32, 33, 1], ![24, -16, 40, 2], ![46, -34, 28, 1],
          ![24, -35, 31, 1], ![32, -38, 28, 2], ![21, -27, 36, 1], ![22, -27, 36, 1],
          ![21, -36, 30, 3], ![21, -37, 30, 1], ![2, 2, 46, 2], ![14, -24, 38, 1],
          ![16, -24, 38, 1], ![40, -36, 28, 4], ![27, -37, 30, 1], ![36, -39, 27, 3],
          ![15, -20, 40, 1], ![49, -14, 35, 7], ![12, -20, 40, 2], ![30, -34, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -28, 36, 1], ![22, -28, 36, 2], ![9, -13, 43, 1], ![21, -20, 40, 1],
          ![9, -10, 44, 1], ![19, -34, 33, 1], ![36, 0, 0, 36], ![22, -37, 31, 1],
          ![32, -27, 36, 1], ![40, -28, 34, 2], ![11, -14, 43, 1], ![25, -20, 40, 1],
          ![30, -28, 36, 1], ![21, -15, 42, 3], ![34, -40, 28, 2], ![17, -30, 36, 1],
          ![19, -30, 36, 1], ![20, -36, 32, 2], ![31, -37, 31, 1], ![36, -19, 39, 1],
          ![22, 0, 44, 11], ![22, -32, 35, 1], ![38, -26, 36, 2], ![18, -27, 38, 1],
          ![6, -9, 45, 3], ![32, -32, 32, 8], ![26, -32, 35, 1], ![24, -34, 34, 1],
          ![10, -19, 42, 1], ![36, -30, 35, 1], ![40, -26, 36, 2], ![18, -18, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -14, 44, 1], ![32, -20, 40, 2], ![12, -22, 41, 1], ![37, 0, 0, 37],
          ![20, -19, 42, 1], ![27, -25, 39, 1], ![20, -12, 44, 4], ![24, -35, 34, 1],
          ![21, -32, 36, 1], ![14, -20, 42, 2], ![21, -36, 33, 3], ![16, -25, 40, 1],
          ![16, -29, 38, 1], ![19, -29, 38, 1], ![24, -24, 40, 2], ![11, -16, 44, 1],
          ![12, -13, 45, 1], ![24, -30, 36, 6], ![11, -19, 43, 1], ![20, -33, 36, 1],
          ![30, -28, 38, 1], ![27, -22, 41, 1], ![24, -20, 42, 2], ![24, -23, 41, 1],
          ![0, 7, 49, 7], ![48, -8, 40, 4], ![22, -28, 39, 1], ![21, -16, 44, 1],
          ![36, -15, 42, 3], ![34, -40, 31, 1], ![44, -16, 40, 2], ![11, -12, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -25, 41, 1], ![38, 0, 0, 38], ![19, -29, 39, 1], ![33, -18, 42, 3],
          ![17, -18, 44, 1], ![9, -13, 46, 1], ![40, -20, 40, 4], ![24, -29, 39, 1],
          ![37, -32, 36, 1], ![26, -34, 36, 2], ![15, -13, 46, 1], ![17, -28, 40, 1],
          ![15, -24, 42, 1], ![19, -30, 39, 1], ![24, 6, 48, 6], ![18, -32, 38, 1],
          ![20, -32, 38, 1], ![20, -28, 40, 2], ![24, -30, 39, 1], ![9, -8, 48, 1],
          ![10, -8, 48, 1], ![27, -39, 33, 3], ![22, -32, 38, 2], ![19, -20, 44, 1],
          ![16, -31, 39, 1], ![36, -12, 44, 4], ![21, -31, 39, 1], ![22, -17, 45, 1],
          ![20, -33, 38, 1], ![31, -37, 35, 1], ![20, -36, 36, 2], ![28, -21, 42, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 0, 39], ![30, -28, 40, 2], ![14, -24, 43, 1], ![20, -30, 40, 1],
          ![21, -30, 40, 1], ![19, -24, 43, 1], ![16, 16, 48, 16], ![63, 0, 36, 9],
          ![19, -34, 38, 1], ![22, -30, 40, 2], ![15, -20, 45, 1], ![24, -34, 38, 1],
          ![46, -32, 36, 1], ![35, -59, 15, 1], ![58, -40, 28, 2], ![14, -18, 46, 1],
          ![15, -18, 46, 1], ![12, -18, 46, 2], ![33, -15, 45, 3], ![20, -38, 36, 1],
          ![38, -32, 38, 1], ![21, -41, 34, 1], ![18, -18, 46, 2], ![26, -41, 34, 1],
          ![14, -13, 48, 1], ![24, 0, 48, 12], ![12, -10, 49, 1], ![21, -32, 40, 1],
          ![22, -32, 40, 1], ![19, -34, 39, 1], ![28, -38, 36, 2], ![14, -14, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -20, 46, 1], ![24, -44, 32, 2], ![15, -29, 42, 1], ![14, -25, 44, 1],
          ![54, -21, 39, 3], ![19, -10, 49, 1], ![56, -36, 32, 4], ![26, -24, 44, 1],
          ![22, -33, 40, 1], ![24, -36, 38, 2], ![19, -35, 39, 1], ![12, -15, 48, 3],
          ![29, -18, 46, 1], ![15, -28, 43, 1], ![36, -14, 46, 2], ![20, -37, 38, 1],
          ![24, -40, 36, 1], ![14, -16, 48, 2], ![22, -32, 41, 1], ![12, -22, 46, 1],
          ![30, -29, 42, 1], ![11, -14, 49, 1], ![54, -30, 36, 6], ![25, -34, 40, 1],
          ![32, -33, 40, 1], ![56, -16, 40, 8], ![35, 7, 49, 7], ![16, -25, 45, 1],
          ![22, -22, 46, 1], ![21, -24, 45, 3], ![28, -30, 42, 2], ![24, -29, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 0, 41], ![12, -18, 48, 2], ![35, -29, 42, 1], ![44, -38, 36, 1],
          ![29, -38, 38, 1], ![55, -33, 33, 11], ![28, -40, 36, 4], ![12, -13, 50, 1],
          ![36, -36, 36, 9], ![54, -44, 30, 2], ![24, -14, 49, 1], ![30, -35, 40, 1],
          ![24, -39, 38, 1], ![19, -19, 48, 1], ![32, -38, 38, 2], ![42, -27, 42, 3],
          ![16, -29, 44, 1], ![12, -14, 50, 2], ![27, -45, 34, 1], ![34, -33, 41, 1],
          ![40, -29, 42, 1], ![17, 17, 51, 17], ![30, -8, 50, 2], ![22, -35, 41, 1],
          ![30, -17, 48, 1], ![24, -28, 44, 4], ![15, -27, 45, 3], ![22, -37, 40, 1],
          ![17, -30, 44, 1], ![18, -32, 43, 1], ![32, -50, 30, 2], ![22, -30, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -34, 42, 1], ![42, 0, 0, 42], ![27, -25, 46, 1], ![26, -39, 39, 1],
          ![13, -22, 48, 1], ![25, -45, 35, 1], ![48, -20, 44, 4], ![18, -22, 48, 1],
          ![16, -31, 44, 1], ![14, -10, 52, 2], ![19, -33, 43, 1], ![30, -49, 32, 1],
          ![30, -27, 45, 3], ![31, -16, 49, 1], ![20, -38, 40, 2], ![24, -19, 49, 1],
          ![26, -31, 44, 1], ![28, -26, 46, 2], ![19, -23, 48, 1], ![30, -39, 39, 3],
          ![15, -28, 46, 1], ![20, -30, 45, 1], ![30, -38, 40, 2], ![30, -33, 43, 1],
          ![35, -34, 42, 1], ![48, -40, 36, 4], ![24, -34, 43, 1], ![24, -28, 46, 1],
          ![19, -24, 48, 1], ![21, -41, 39, 1], ![36, -42, 36, 6], ![26, -41, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -45, 36, 1], ![28, -50, 32, 2], ![38, -32, 43, 1], ![43, 0, 0, 43],
          ![15, -20, 50, 1], ![33, -21, 48, 3], ![0, 8, 56, 8], ![26, 0, 52, 13],
          ![36, -37, 41, 1], ![30, -36, 42, 2], ![39, -40, 39, 1], ![21, -20, 50, 1],
          ![17, -30, 46, 1], ![31, -17, 50, 1], ![40, -38, 40, 2], ![21, -34, 44, 1],
          ![27, -24, 48, 3], ![30, -40, 40, 2], ![14, -24, 49, 1], ![32, -33, 44, 1],
          ![26, -34, 44, 1], ![19, -24, 49, 1], ![62, -32, 38, 2], ![30, -24, 48, 3],
          ![16, -22, 50, 1], ![24, -40, 40, 4], ![15, -27, 48, 1], ![18, -27, 48, 1],
          ![28, -35, 42, 7], ![14, -20, 51, 1], ![20, -16, 52, 2], ![20, -37, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -13, 53, 1], ![32, -54, 30, 2], ![33, -42, 39, 3], ![22, -25, 49, 1],
          ![20, -39, 42, 1], ![29, -35, 44, 1], ![44, 0, 0, 44], ![19, -28, 48, 1],
          ![20, -28, 48, 1], ![18, 18, 54, 18], ![34, -40, 41, 1], ![32, -35, 44, 1],
          ![15, -24, 50, 1], ![20, -38, 43, 1], ![22, -28, 48, 2], ![12, -13, 54, 1],
          ![20, -24, 50, 1], ![28, -48, 36, 2], ![19, -33, 46, 1], ![36, -42, 40, 1],
          ![18, -12, 54, 3], ![34, -44, 39, 1], ![22, -24, 50, 2], ![16, -25, 50, 1],
          ![24, -29, 48, 1], ![32, -24, 48, 8], ![16, -10, 55, 1], ![57, -30, 42, 3],
          ![38, -37, 43, 1], ![29, -33, 46, 1], ![18, -20, 52, 2], ![30, -35, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -23, 51, 1], ![32, -28, 48, 2], ![29, -39, 43, 1], ![28, 7, 56, 7],
          ![26, -25, 50, 1], ![31, -39, 43, 1], ![60, -36, 36, 12], ![11, -16, 54, 1],
          ![38, -27, 48, 1], ![26, -34, 46, 2], ![36, -42, 41, 1], ![16, -29, 49, 1],
          ![29, -50, 36, 1], ![21, -36, 45, 3], ![24, -26, 50, 2], ![24, -35, 46, 1],
          ![22, -37, 45, 1], ![34, -44, 40, 2], ![17, -25, 51, 1], ![26, -37, 45, 1],
          ![34, -43, 41, 1], ![15, -14, 55, 1], ![42, -54, 32, 2], ![18, -32, 48, 1],
          ![66, -45, 33, 3], ![0, 20, 60, 4], ![29, -39, 44, 1], ![19, -10, 56, 1],
          ![32, -35, 46, 1], ![24, -30, 49, 1], ![22, -32, 48, 2], ![27, -42, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -25, 49, 1], ![40, -16, 52, 2], ![27, -38, 45, 1], ![24, -40, 44, 1],
          ![16, -31, 49, 1], ![15, -29, 50, 1], ![8, -12, 56, 4], ![20, -29, 50, 1],
          ![16, -27, 51, 1], ![30, -36, 46, 2], ![63, -18, 45, 9], ![44, -28, 48, 1],
          ![20, -39, 45, 1], ![27, -37, 46, 1], ![46, 0, 0, 46], ![16, -17, 55, 1],
          ![25, -44, 42, 1], ![12, -18, 54, 6], ![27, -47, 40, 1], ![20, -30, 50, 1],
          ![21, -30, 50, 1], ![19, -28, 51, 1], ![24, -44, 42, 2], ![26, -34, 48, 1],
          ![24, -38, 46, 1], ![28, -40, 44, 4], ![41, -49, 38, 1], ![34, -33, 48, 1],
          ![42, -42, 42, 3], ![26, -40, 45, 1], ![28, 0, 56, 14], ![30, -38, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -33, 49, 1], ![28, -38, 46, 2], ![19, 19, 57, 19], ![30, -27, 51, 3],
          ![36, -31, 49, 1], ![35, -43, 43, 1], ![40, 8, 56, 8], ![34, -38, 46, 1],
          ![12, -17, 56, 1], ![38, -50, 38, 2], ![15, -20, 55, 1], ![17, -32, 50, 1],
          ![12, -23, 54, 1], ![19, -30, 51, 1], ![6, 0, 60, 6], ![43, -32, 48, 1],
          ![22, -43, 44, 1], ![44, -20, 52, 2], ![24, -30, 51, 1], ![47, 0, 0, 47],
          ![22, -40, 46, 1], ![60, -30, 45, 3], ![38, -38, 46, 2], ![14, -24, 54, 1],
          ![16, -24, 54, 1], ![28, -48, 40, 4], ![31, -34, 49, 1], ![20, -37, 48, 1],
          ![24, -35, 49, 1], ![12, -22, 55, 1], ![28, -16, 56, 2], ![18, -27, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -24, 54, 3], ![24, -10, 58, 2], ![32, -42, 45, 1], ![29, -44, 44, 1],
          ![26, -50, 40, 1], ![63, -35, 42, 7], ![48, -52, 36, 4], ![33, -36, 48, 3],
          ![12, -23, 55, 1], ![38, -26, 52, 2], ![15, -28, 53, 1], ![24, -38, 48, 1],
          ![25, -38, 48, 1], ![26, -32, 51, 1], ![24, -34, 50, 2], ![22, -20, 56, 1],
          ![24, -45, 44, 1], ![24, -30, 52, 2], ![27, -15, 57, 3], ![24, -20, 56, 1],
          ![20, -35, 50, 1], ![43, -22, 53, 1], ![54, -30, 48, 2], ![77, 0, 44, 11],
          ![38, -37, 48, 1], ![48, 0, 0, 48], ![27, -23, 55, 1], ![26, -39, 48, 1],
          ![17, -22, 56, 1], ![30, -44, 45, 1], ![30, -56, 36, 2], ![16, -25, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -29, 53, 1], ![40, -58, 34, 2], ![31, -39, 48, 1], ![36, -42, 46, 1],
          ![18, -27, 54, 3], ![15, -23, 56, 1], ![28, -20, 56, 4], ![30, -43, 46, 1],
          ![34, -39, 48, 1], ![24, -36, 50, 2], ![25, -25, 55, 1], ![0, 9, 63, 9],
          ![26, -25, 55, 1], ![35, -33, 51, 1], ![24, -40, 48, 2], ![44, -35, 49, 1],
          ![22, -35, 51, 1], ![28, -40, 48, 2], ![65, -39, 39, 13], ![34, -29, 53, 1],
          ![24, -39, 49, 1], ![21, -29, 54, 1], ![36, -24, 54, 6], ![16, -19, 58, 1],
          ![31, -22, 56, 1], ![8, -12, 60, 4], ![21, -27, 55, 1], ![14, -25, 56, 1],
          ![26, -29, 54, 1], ![33, -45, 45, 3], ![52, -30, 50, 2], ![17, -30, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 0, 0, 49], ![26, -24, 56, 2], ![22, -40, 49, 1], ![27, -38, 50, 1],
          ![36, -49, 43, 1], ![27, -40, 49, 1], ![24, -24, 56, 4], ![25, -42, 48, 1],
          ![42, -39, 48, 3], ![38, -58, 36, 2], ![37, -37, 50, 1], ![20, -33, 53, 1],
          ![16, -31, 54, 1], ![15, -24, 57, 1], ![20, -26, 56, 2], ![45, -24, 54, 3],
          ![32, -27, 55, 1], ![32, -34, 52, 2], ![11, -19, 59, 1], ![16, -27, 56, 1],
          ![26, -31, 54, 1], ![50, -44, 45, 1], ![34, -34, 52, 2], ![18, -22, 58, 1],
          ![22, -27, 56, 1], ![28, -48, 44, 4], ![21, -24, 57, 3], ![30, -43, 48, 1],
          ![38, -42, 48, 1], ![20, -30, 55, 1], ![20, -36, 52, 2], ![15, -28, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -17, 60, 1], ![24, -30, 54, 6], ![19, -20, 59, 1], ![36, -41, 49, 1],
          ![30, -40, 50, 1], ![37, -37, 51, 1], ![32, -40, 48, 8], ![42, -49, 42, 7],
          ![25, -28, 56, 1], ![30, -40, 50, 2], ![31, -27, 56, 1], ![16, -24, 58, 1],
          ![36, -27, 54, 9], ![35, -38, 51, 1], ![40, -46, 46, 2], ![36, -47, 46, 1],
          ![21, -24, 58, 1], ![28, -28, 56, 2], ![15, -19, 60, 1], ![30, -15, 60, 3],
          ![54, -43, 46, 1], ![35, -52, 43, 1], ![38, -58, 38, 2], ![30, -48, 46, 1],
          ![44, -44, 44, 11], ![48, -20, 56, 4], ![35, -30, 55, 1], ![40, -40, 50, 1],
          ![22, -42, 50, 1], ![26, -32, 55, 1], ![12, -18, 60, 6], ![29, -34, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -24, 58, 1], ![40, -36, 52, 2], ![26, -44, 49, 1], ![20, -37, 53, 1],
          ![22, -35, 54, 1], ![27, -45, 48, 3], ![44, -24, 56, 4], ![29, -30, 56, 1],
          ![40, -48, 46, 1], ![38, -48, 46, 2], ![44, -38, 51, 1], ![20, -29, 57, 1],
          ![22, -43, 50, 1], ![20, -18, 61, 1], ![24, -46, 48, 2], ![18, -27, 58, 1],
          ![51, 0, 0, 51], ![8, 2, 66, 2], ![20, -38, 53, 1], ![17, -32, 56, 1],
          ![14, -25, 59, 1], ![17, -25, 59, 1], ![34, -46, 48, 2], ![48, -57, 39, 3],
          ![32, -45, 49, 1], ![32, 8, 64, 8], ![27, -42, 51, 1], ![12, -23, 60, 1],
          ![19, -28, 58, 1], ![17, -23, 60, 1], ![28, -40, 52, 2], ![14, -10, 64, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -35, 55, 1], ![32, -20, 60, 2], ![21, 21, 63, 21], ![25, -28, 58, 1],
          ![26, -39, 53, 1], ![35, -38, 53, 1], ![36, -52, 44, 4], ![16, -29, 58, 1],
          ![24, -43, 51, 1], ![30, -54, 42, 6], ![21, -29, 58, 1], ![30, -35, 55, 1],
          ![30, -48, 48, 1], ![25, -45, 50, 1], ![44, -46, 48, 2], ![22, -38, 54, 1],
          ![47, -42, 50, 1], ![28, -48, 48, 2], ![31, -45, 50, 1], ![27, -38, 54, 1],
          ![21, -24, 60, 3], ![35, -43, 51, 1], ![32, -28, 58, 2], ![34, -25, 59, 1],
          ![34, -33, 56, 1], ![52, 0, 0, 52], ![40, -34, 55, 1], ![39, -36, 54, 3],
          ![27, -52, 46, 1], ![19, -35, 56, 1], ![24, -30, 58, 2], ![24, -39, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -35, 56, 1], ![40, -20, 60, 2], ![27, -37, 55, 1], ![36, -52, 46, 1],
          ![40, -45, 50, 1], ![27, -48, 49, 1], ![84, 0, 48, 12], ![37, -38, 54, 1],
          ![44, -48, 48, 1], ![70, -42, 42, 14], ![27, -45, 51, 1], ![16, -27, 60, 1],
          ![24, -29, 59, 1], ![45, 9, 63, 9], ![36, -34, 56, 2], ![18, -32, 58, 1],
          ![20, -32, 58, 1], ![20, -36, 56, 2], ![45, -43, 51, 1], ![29, -40, 54, 1],
          ![32, -47, 50, 1], ![29, -29, 59, 1], ![22, -32, 58, 2], ![42, -38, 54, 1],
          ![36, -24, 60, 3], ![44, -20, 60, 4], ![31, -29, 59, 1], ![20, -39, 55, 1],
          ![22, -28, 60, 1], ![21, -41, 54, 1], ![20, -28, 60, 2], ![48, -57, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -31, 59, 1], ![32, -44, 52, 2], ![21, -31, 59, 1], ![53, 0, 0, 53],
          ![27, -28, 60, 1], ![31, -41, 54, 1], ![32, 0, 64, 16], ![42, -37, 55, 1],
          ![26, -31, 59, 1], ![14, -24, 62, 2], ![3, 3, 69, 3], ![19, -34, 58, 1],
          ![21, -34, 58, 1], ![26, -40, 55, 1], ![30, -28, 60, 2], ![22, -27, 61, 1],
          ![32, -47, 51, 1], ![60, -54, 42, 6], ![26, -44, 53, 1], ![20, -30, 60, 1],
          ![21, -30, 60, 1], ![43, -42, 53, 1], ![38, -20, 62, 2], ![35, -52, 48, 1],
          ![12, -20, 64, 1], ![72, -28, 52, 4], ![15, -23, 63, 1], ![40, -39, 55, 1],
          ![18, -30, 60, 3], ![19, -23, 63, 1], ![28, -46, 52, 2], ![37, -58, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -31, 59, 1], ![24, 0, 68, 2], ![41, -47, 51, 1], ![33, -42, 54, 3],
          ![14, -21, 63, 7], ![14, -24, 63, 1], ![16, -20, 64, 4], ![44, -43, 53, 1],
          ![39, -38, 56, 1], ![22, 22, 66, 22], ![19, -34, 59, 1], ![35, -50, 50, 1],
          ![27, -40, 56, 1], ![27, -42, 55, 1], ![54, 0, 0, 54], ![26, -44, 54, 1],
          ![35, -30, 60, 1], ![28, -26, 62, 2], ![19, -30, 61, 1], ![32, -40, 56, 1],
          ![31, -44, 54, 1], ![60, -42, 51, 3], ![30, -26, 62, 2], ![20, -39, 57, 1],
          ![31, -54, 48, 1], ![72, -40, 48, 8], ![25, -37, 58, 1], ![22, -43, 55, 1],
          ![32, -57, 46, 1], ![27, -43, 55, 1], ![52, -44, 52, 2], ![24, -45, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -60, 42, 3], ![42, -64, 40, 2], ![29, -45, 54, 1], ![32, -43, 55, 1],
          ![39, -44, 54, 1], ![36, -34, 59, 1], ![28, -32, 60, 4], ![30, -54, 48, 3],
          ![24, -38, 58, 1], ![18, -10, 68, 2], ![15, -27, 63, 1], ![7, 0, 70, 7],
          ![46, -34, 58, 1], ![37, -43, 55, 1], ![48, -38, 56, 2], ![30, -38, 58, 1],
          ![31, -42, 56, 1], ![24, -34, 60, 2], ![57, -39, 54, 3], ![44, -44, 54, 1],
          ![38, -47, 53, 1], ![27, -32, 61, 1], ![18, -30, 62, 2], ![24, -39, 58, 1],
          ![20, -35, 60, 1], ![48, -48, 48, 12], ![25, -43, 56, 1], ![20, -33, 61, 1],
          ![37, -42, 56, 1], ![25, -45, 55, 1], ![32, -34, 60, 2], ![19, -20, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -14, 68, 1], ![28, -30, 62, 2], ![31, -45, 55, 1], ![30, -35, 60, 1],
          ![60, -39, 54, 3], ![19, -29, 63, 1], ![56, -36, 56, 4], ![41, -42, 56, 1],
          ![26, -49, 53, 1], ![34, -50, 52, 2], ![27, -38, 59, 1], ![48, -30, 60, 3],
          ![12, -7, 70, 1], ![35, -27, 63, 1], ![24, -36, 60, 2], ![30, -54, 50, 1],
          ![12, -22, 66, 1], ![26, -44, 56, 2], ![32, -38, 59, 1], ![16, -25, 65, 1],
          ![27, -48, 54, 1], ![21, -39, 59, 1], ![30, -18, 66, 6], ![21, -22, 66, 1],
          ![26, -39, 59, 1], ![20, -36, 60, 4], ![31, -56, 49, 1], ![24, -45, 56, 1],
          ![22, -28, 64, 1], ![21, -30, 63, 3], ![20, -28, 64, 2], ![50, -39, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -47, 55, 1], ![32, -12, 68, 2], ![41, -35, 60, 1], ![32, -37, 60, 1],
          ![27, -28, 64, 1], ![22, -40, 59, 1], ![56, 0, 0, 56], ![25, -42, 58, 1],
          ![36, -36, 60, 3], ![50, -26, 62, 2], ![77, -22, 55, 11], ![24, -29, 64, 1],
          ![30, -42, 58, 1], ![18, -32, 63, 1], ![30, -28, 64, 2], ![36, -45, 54, 9],
          ![32, -28, 64, 1], ![24, -34, 62, 2], ![27, -48, 55, 1], ![19, -30, 64, 1],
          ![14, -25, 66, 1], ![23, 23, 69, 23], ![30, -46, 56, 2], ![34, 0, 68, 17],
          ![27, -50, 54, 1], ![40, -36, 60, 4], ![36, -30, 63, 3], ![32, -50, 54, 1],
          ![20, -33, 63, 1], ![31, -41, 59, 1], ![32, -34, 62, 2], ![24, -33, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -31, 64, 1], ![72, -12, 60, 6], ![21, -31, 64, 1], ![32, -47, 56, 1],
          ![91, 0, 52, 13], ![20, -38, 61, 1], ![40, -52, 52, 4], ![26, -40, 60, 1],
          ![24, -44, 58, 1], ![14, -14, 70, 2], ![19, -34, 63, 1], ![29, -44, 58, 1],
          ![66, -24, 60, 3], ![42, -28, 63, 7], ![24, -20, 68, 2], ![26, -12, 70, 1],
          ![25, -48, 56, 1], ![30, -40, 60, 2], ![31, -31, 64, 1], ![57, 0, 0, 57],
          ![13, -22, 68, 1], ![20, -30, 65, 1], ![30, -36, 62, 2], ![34, -48, 56, 1],
          ![36, -40, 60, 1], ![48, -56, 48, 8], ![47, -48, 55, 1], ![35, -18, 68, 1],
          ![19, -28, 66, 1], ![35, -50, 55, 1], ![60, -30, 60, 6], ![46, -70, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -23, 68, 1], ![48, -46, 56, 2], ![39, -33, 63, 1], ![25, -28, 66, 1],
          ![49, -50, 54, 1], ![39, -51, 54, 3], ![44, -28, 64, 4], ![26, -42, 60, 1],
          ![27, -42, 60, 1], ![38, -36, 62, 2], ![22, -20, 69, 1], ![19, -34, 64, 1],
          ![21, -34, 64, 1], ![31, -44, 59, 1], ![42, -48, 56, 2], ![19, -24, 68, 1],
          ![36, 9, 72, 9], ![24, -46, 58, 2], ![22, -32, 65, 1], ![44, -30, 64, 1],
          ![46, -44, 58, 1], ![36, -30, 65, 1], ![32, -28, 66, 2], ![30, -42, 60, 3],
          ![32, -50, 56, 1], ![36, -32, 64, 4], ![19, -35, 64, 1], ![22, -35, 64, 1],
          ![35, -28, 66, 1], ![31, -52, 55, 1], ![38, -56, 52, 2], ![30, -47, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -33, 65, 1], ![58, 0, 0, 58], ![33, -48, 57, 3], ![30, -49, 57, 1],
          ![29, -54, 54, 1], ![11, -17, 71, 1], ![40, -32, 64, 4], ![34, -54, 54, 1],
          ![28, -35, 63, 7], ![54, -18, 66, 6], ![15, -29, 67, 1], ![32, -30, 66, 1],
          ![30, -44, 60, 1], ![20, -34, 65, 1], ![24, -44, 60, 2], ![51, -40, 60, 1],
          ![29, -48, 58, 1], ![24, -26, 68, 2], ![15, -27, 68, 1], ![21, -32, 66, 1],
          ![30, -54, 54, 3], ![57, -47, 56, 1], ![28, -48, 58, 2], ![24, -43, 61, 1],
          ![24, -39, 63, 1], ![44, -56, 52, 4], ![35, -38, 63, 1], ![45, -42, 60, 3],
          ![20, -35, 65, 1], ![29, -39, 63, 1], ![48, -70, 42, 2], ![15, -28, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -44, 60, 1], ![10, -16, 72, 2], ![29, -49, 58, 1], ![37, -52, 56, 1],
          ![24, -33, 66, 1], ![25, -33, 66, 1], ![24, 24, 72, 24], ![34, -49, 58, 1],
          ![25, -28, 68, 1], ![34, -26, 68, 2], ![35, -29, 67, 1], ![36, -39, 63, 1],
          ![31, -56, 54, 1], ![33, -45, 60, 3], ![20, -38, 64, 2], ![14, -21, 70, 7],
          ![59, 0, 0, 59], ![24, -46, 60, 2], ![67, -58, 49, 1], ![24, -29, 68, 1],
          ![37, -62, 50, 1], ![41, -49, 58, 1], ![30, -38, 64, 2], ![34, -33, 66, 1],
          ![87, -60, 42, 3], ![24, -16, 72, 4], ![35, -55, 55, 1], ![0, 11, 77, 11],
          ![47, -52, 56, 1], ![27, -47, 60, 1], ![28, -16, 72, 2], ![18, -27, 69, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -45, 61, 1], ![70, -44, 56, 2], ![29, -49, 59, 1], ![34, -45, 61, 1],
          ![46, -49, 58, 1], ![60, -58, 51, 1], ![76, -40, 56, 4], ![34, -49, 59, 1],
          ![36, -47, 60, 1], ![30, -54, 56, 2], ![27, -27, 69, 3], ![52, -52, 52, 13],
          ![27, -40, 64, 1], ![19, -23, 71, 1], ![36, -54, 56, 2], ![27, -48, 60, 1],
          ![16, -29, 69, 1], ![36, 0, 72, 18], ![20, -34, 67, 1], ![32, -48, 60, 1],
          ![51, -56, 54, 1], ![29, -55, 56, 1], ![32, -44, 62, 2], ![18, -32, 68, 1],
          ![20, -32, 68, 1], ![80, -48, 48, 16], ![25, -43, 63, 1], ![26, -41, 64, 1],
          ![42, -57, 54, 3], ![21, -37, 66, 1], ![22, -32, 68, 2], ![35, -52, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![56, -52, 56, 1], ![48, -50, 58, 2], ![27, -37, 66, 1], ![36, -66, 48, 3],
          ![38, -52, 58, 1], ![35, -54, 57, 1], ![28, -48, 60, 4], ![42, -48, 60, 1],
          ![40, -52, 58, 1], ![42, -14, 72, 2], ![35, -63, 49, 7], ![36, -41, 64, 1],
          ![16, -31, 69, 1], ![26, -40, 65, 1], ![84, -54, 48, 6], ![25, -38, 66, 1],
          ![44, -63, 51, 1], ![30, -56, 56, 2], ![30, -48, 61, 1], ![30, -33, 68, 1],
          ![26, -50, 60, 1], ![36, -54, 57, 3], ![30, -46, 62, 2], ![42, -47, 61, 1],
          ![24, -34, 68, 1], ![88, -60, 44, 4], ![40, -34, 67, 1], ![22, -43, 64, 1],
          ![38, -32, 68, 1], ![27, -43, 64, 1], ![32, -50, 60, 2], ![29, -34, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![54, -21, 69, 3], ![52, -74, 42, 2], ![11, -15, 75, 1], ![32, -43, 64, 1],
          ![21, -30, 70, 1], ![51, -57, 55, 1], ![36, -56, 56, 4], ![21, -24, 72, 3],
          ![30, -59, 55, 1], ![22, -30, 70, 2], ![15, -28, 71, 1], ![22, -33, 69, 1],
          ![36, -31, 69, 1], ![27, -53, 59, 1], ![48, -56, 56, 2], ![32, -53, 59, 1],
          ![61, 0, 0, 61], ![98, 0, 56, 14], ![81, -45, 54, 9], ![29, -40, 66, 1],
          ![34, -58, 56, 1], ![27, -50, 61, 1], ![30, -30, 70, 2], ![34, -44, 64, 1],
          ![32, -40, 66, 1], ![84, -24, 60, 12], ![45, -59, 55, 1], ![36, -44, 64, 1],
          ![44, -33, 66, 11], ![36, -42, 65, 1], ![52, -68, 48, 2], ![42, -53, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -39, 67, 1], ![48, -46, 62, 2], ![25, -39, 67, 1], ![20, -37, 68, 1],
          ![42, -45, 63, 3], ![49, -65, 51, 1], ![16, -24, 72, 8], ![27, -32, 70, 1],
          ![30, -39, 67, 1], ![50, -50, 60, 2], ![35, -47, 63, 1], ![18, -27, 72, 3],
          ![44, -63, 53, 1], ![17, -33, 70, 1], ![64, -50, 58, 2], ![22, -42, 66, 1],
          ![32, -53, 60, 1], ![52, -50, 60, 2], ![35, -39, 67, 1], ![20, -38, 68, 1],
          ![50, -58, 56, 1], ![30, -48, 63, 1], ![42, -60, 54, 6], ![32, -35, 69, 1],
          ![32, -42, 66, 1], ![56, -56, 56, 4], ![34, -48, 63, 1], ![42, -45, 64, 1],
          ![30, -38, 68, 1], ![81, -66, 45, 3], ![28, -50, 62, 2], ![32, -33, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -42, 66, 1], ![62, 0, 0, 62], ![41, -67, 51, 1], ![52, -43, 64, 1],
          ![34, -38, 68, 1], ![22, -32, 71, 1], ![40, -36, 68, 4], ![30, -59, 57, 1],
          ![48, -57, 57, 3], ![38, -50, 62, 2], ![29, -39, 68, 1], ![44, -60, 56, 1],
          ![70, -63, 49, 7], ![31, -39, 68, 1], ![40, -26, 72, 2], ![18, -21, 75, 3],
          ![30, -53, 61, 1], ![32, -34, 70, 2], ![19, -33, 71, 1], ![34, -53, 61, 1],
          ![34, -58, 58, 1], ![39, -49, 63, 1], ![34, -34, 70, 2], ![30, -35, 70, 1],
          ![36, -39, 68, 1], ![8, 0, 80, 8], ![45, -12, 75, 3], ![36, -55, 60, 1],
          ![54, -44, 64, 1], ![29, -33, 71, 1], ![30, -48, 64, 2], ![30, -33, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![52, -53, 60, 1], ![36, -42, 66, 6], ![46, -56, 59, 1], ![44, -58, 58, 1],
          ![24, -45, 66, 1], ![27, -45, 66, 1], ![80, -40, 60, 4], ![44, -43, 66, 1],
          ![26, -49, 64, 1], ![34, -30, 72, 2], ![15, -24, 75, 1], ![26, -29, 73, 1],
          ![48, -75, 45, 3], ![45, -55, 60, 1], ![40, -48, 64, 2], ![26, -37, 70, 1],
          ![46, -55, 60, 1], ![38, -40, 68, 2], ![34, -28, 73, 1], ![63, 0, 0, 63],
          ![38, 0, 76, 19], ![35, -64, 55, 1], ![38, -30, 72, 2], ![25, -42, 68, 1],
          ![16, -22, 76, 1], ![20, -32, 72, 4], ![30, -44, 67, 1], ![27, -50, 64, 1],
          ![22, -38, 70, 1], ![55, -48, 63, 1], ![72, -30, 66, 6], ![42, -47, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -38, 70, 1], ![20, -38, 70, 2], ![35, -44, 67, 1], ![36, -57, 60, 1],
          ![26, -25, 75, 1], ![21, -15, 78, 3], ![44, -48, 64, 4], ![16, -29, 74, 1],
          ![24, -43, 68, 1], ![30, -38, 70, 2], ![38, -52, 63, 1], ![26, -41, 69, 1],
          ![20, -39, 70, 1], ![18, -32, 73, 1], ![32, -54, 62, 2], ![40, -65, 55, 1],
          ![30, -57, 60, 3], ![40, -46, 66, 2], ![85, -51, 51, 17], ![34, -43, 68, 1],
          ![30, -53, 63, 1], ![27, -37, 71, 1], ![26, 26, 78, 26], ![42, -39, 69, 3],
          ![44, -59, 59, 1], ![36, -20, 76, 4], ![49, -45, 66, 1], ![25, -48, 66, 1],
          ![57, -62, 56, 1], ![42, -40, 69, 1], ![36, -64, 56, 2], ![26, -40, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -33, 73, 1], ![44, -54, 62, 2], ![45, -57, 60, 3], ![22, -25, 76, 1],
          ![30, -40, 70, 1], ![35, -50, 65, 1], ![64, 0, 0, 64], ![36, -37, 71, 1],
          ![36, -44, 68, 1], ![72, -60, 54, 6], ![37, -37, 71, 1], ![32, -30, 74, 1],
          ![22, -43, 69, 1], ![55, 11, 77, 11], ![56, -56, 56, 14], ![39, -44, 68, 1],
          ![36, -40, 70, 1], ![28, -36, 72, 2], ![39, -54, 63, 1], ![34, -33, 73, 1],
          ![54, -63, 54, 9], ![25, -29, 75, 1], ![30, -56, 62, 2], ![45, -62, 58, 1],
          ![32, -53, 64, 1], ![24, -36, 72, 4], ![31, -34, 73, 1], ![42, -75, 48, 3],
          ![54, -50, 64, 1], ![20, -30, 75, 1], ![28, -26, 76, 2], ![22, -42, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -25, 76, 1], ![44, -34, 72, 2], ![22, -40, 71, 1], ![26, -27, 76, 1],
          ![22, -33, 74, 1], ![27, -52, 65, 1], ![0, 12, 84, 12], ![34, -50, 66, 1],
          ![32, -42, 70, 1], ![50, -38, 70, 2], ![27, -33, 74, 1], ![31, -54, 64, 1],
          ![37, -50, 66, 1], ![45, -54, 63, 3], ![22, -28, 76, 2], ![50, -48, 66, 1],
          ![24, -45, 69, 1], ![42, -60, 60, 2], ![25, -49, 67, 1], ![30, -47, 68, 1],
          ![30, -49, 67, 1], ![35, -21, 77, 7], ![38, -18, 78, 2], ![26, -34, 74, 1],
          ![60, -57, 60, 3], ![48, -32, 72, 8], ![35, -49, 67, 1], ![20, -37, 73, 1],
          ![29, -34, 74, 1], ![39, -40, 71, 1], ![62, -88, 36, 2], ![45, -60, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -55, 64, 1], ![32, -28, 76, 2], ![34, -60, 61, 1], ![25, -48, 68, 1],
          ![24, -35, 74, 1], ![37, -55, 64, 1], ![44, -60, 60, 4], ![30, -44, 70, 1],
          ![24, -30, 76, 1], ![24, -44, 70, 2], ![93, -48, 57, 3], ![32, -52, 66, 1],
          ![35, -48, 68, 1], ![24, -38, 73, 1], ![24, -40, 72, 2], ![35, -44, 70, 1],
          ![36, -52, 66, 1], ![36, -60, 60, 6], ![35, -54, 65, 1], ![44, -55, 64, 1],
          ![31, -56, 64, 1], ![25, -45, 70, 1], ![74, -50, 62, 2], ![34, -23, 78, 1],
          ![36, -56, 64, 1], ![56, -52, 64, 4], ![29, -43, 71, 1], ![30, -43, 71, 1],
          ![30, -24, 78, 3], ![29, -53, 66, 1], ![12, -20, 80, 2], ![26, -39, 73, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -49, 68, 1], ![42, -48, 68, 2], ![35, -53, 66, 1], ![48, -81, 45, 3],
          ![50, -49, 67, 1], ![14, -24, 79, 1], ![60, -32, 72, 4], ![36, -55, 65, 1],
          ![20, -35, 75, 1], ![70, -44, 66, 2], ![39, -38, 73, 1], ![45, -44, 70, 1],
          ![34, -39, 73, 1], ![39, -43, 71, 1], ![66, 0, 0, 66], ![42, -35, 74, 1],
          ![84, -14, 70, 7], ![28, -50, 68, 2], ![51, -64, 59, 1], ![36, -59, 63, 1],
          ![44, -53, 66, 1], ![27, 27, 81, 27], ![34, -50, 68, 2], ![50, -48, 68, 1],
          ![32, -23, 79, 1], ![28, -32, 76, 4], ![41, -59, 63, 1], ![26, -49, 69, 1],
          ![46, -55, 65, 1], ![91, -26, 65, 13], ![36, -54, 66, 2], ![32, -47, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -42, 72, 3], ![34, -64, 60, 2], ![17, -23, 80, 1], ![44, -30, 76, 1],
          ![24, -39, 74, 1], ![21, -29, 78, 1], ![32, -40, 72, 8], ![42, -72, 54, 3],
          ![22, -23, 80, 1], ![26, -34, 76, 2], ![37, -45, 71, 1], ![40, -69, 57, 1],
          ![26, -37, 75, 1], ![27, -37, 75, 1], ![40, -58, 64, 2], ![44, -63, 61, 1],
          ![22, -35, 76, 1], ![14, -24, 80, 2], ![33, -36, 75, 3], ![40, -65, 60, 1],
          ![22, -40, 74, 1], ![27, -35, 76, 1], ![30, -48, 70, 2], ![70, -35, 70, 7],
          ![44, -49, 69, 1], ![48, -36, 72, 12], ![35, -54, 67, 1], ![16, -25, 80, 1],
          ![38, -52, 68, 1], ![27, -38, 75, 1], ![34, -44, 72, 2], ![36, -37, 75, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -47, 71, 1], ![28, -30, 78, 2], ![32, -58, 65, 1], ![67, 0, 0, 67],
          ![27, -30, 78, 3], ![21, -41, 74, 1], ![40, -20, 80, 4], ![26, -41, 74, 1],
          ![46, -59, 64, 1], ![38, -56, 66, 2], ![44, -50, 69, 1], ![48, -42, 72, 3],
          ![56, -45, 70, 1], ![31, -41, 74, 1], ![30, -36, 76, 2], ![18, -32, 78, 1],
          ![22, -37, 76, 1], ![42, -44, 72, 2], ![39, -35, 76, 1], ![26, -37, 76, 1],
          ![26, -50, 70, 1], ![26, -44, 73, 1], ![90, -54, 54, 18], ![30, -59, 65, 1],
          ![44, -60, 64, 1], ![16, -24, 80, 8], ![31, -44, 73, 1], ![31, -54, 68, 1],
          ![40, -43, 73, 1], ![39, -51, 69, 3], ![32, -50, 70, 2], ![20, -33, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -38, 76, 1], ![38, -36, 76, 2], ![30, -40, 75, 1], ![14, -25, 81, 1],
          ![56, -39, 73, 1], ![41, -41, 74, 1], ![36, -60, 64, 4], ![34, -58, 66, 1],
          ![36, -39, 75, 3], ![38, -46, 72, 2], ![39, -44, 73, 1], ![40, -73, 56, 1],
          ![30, -33, 78, 1], ![31, -60, 65, 1], ![32, -58, 66, 2], ![51, -66, 60, 3],
          ![44, -54, 68, 1], ![32, -38, 76, 2], ![63, -21, 77, 7], ![35, -38, 76, 1],
          ![26, -34, 78, 1], ![47, -38, 75, 1], ![50, -34, 76, 2], ![50, -59, 65, 1],
          ![52, -67, 60, 1], ![68, 0, 0, 68], ![63, -81, 48, 3], ![24, -44, 74, 1],
          ![27, -52, 70, 1], ![32, -50, 71, 1], ![44, -24, 80, 2], ![49, -54, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![54, -53, 68, 1], ![0, 30, 90, 6], ![59, -45, 71, 1], ![24, -40, 76, 1],
          ![21, -30, 80, 1], ![36, -54, 69, 1], ![64, -76, 52, 4], ![50, -58, 66, 1],
          ![29, -40, 76, 1], ![22, -30, 80, 2], ![39, -54, 69, 1], ![25, -24, 82, 1],
          ![33, -48, 72, 3], ![15, -28, 81, 1], ![34, -56, 68, 2], ![30, -47, 73, 1],
          ![22, -43, 75, 1], ![52, -50, 70, 2], ![27, -43, 75, 1], ![60, -24, 78, 3],
          ![32, -45, 74, 1], ![44, -54, 69, 1], ![24, -36, 78, 2], ![34, -55, 69, 1],
          ![32, -43, 75, 1], ![28, 28, 84, 28], ![32, -62, 65, 1], ![56, -54, 68, 1],
          ![38, -47, 73, 1], ![37, -45, 74, 1], ![12, -18, 84, 6], ![44, -55, 66, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -59, 67, 1], ![20, -26, 82, 2], ![27, -52, 71, 1], ![40, -57, 68, 1],
          ![42, -55, 69, 1], ![45, -54, 69, 3], ![40, -72, 56, 8], ![26, -42, 76, 1],
          ![27, -42, 76, 1], ![50, -66, 62, 2], ![31, -56, 69, 1], ![59, -58, 66, 1],
          ![51, -52, 70, 1], ![27, -35, 79, 1], ![32, -54, 70, 2], ![30, -58, 68, 1],
          ![69, 0, 0, 69], ![40, -70, 60, 2], ![45, -59, 67, 1], ![26, -49, 73, 1],
          ![61, -54, 68, 1], ![25, -45, 75, 1], ![22, -38, 78, 2], ![18, -27, 81, 9],
          ![24, -43, 76, 1], ![28, -32, 80, 4], ![31, -45, 75, 1], ![34, -65, 64, 1],
          ![38, -37, 78, 1], ![39, -28, 81, 1], ![54, -56, 68, 2], ![36, -55, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block060Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -34, 80, 1], ![32, -38, 78, 2], ![36, -66, 63, 3], ![34, -43, 76, 1],
          ![26, -39, 78, 1], ![31, -59, 68, 1], ![52, -48, 72, 4], ![27, -48, 74, 1],
          ![36, -59, 68, 1], ![42, -60, 66, 6], ![39, -35, 79, 1], ![32, -48, 74, 1],
          ![40, -45, 75, 1], ![43, -67, 63, 1], ![48, -50, 72, 2], ![46, -62, 66, 1],
          ![20, -35, 80, 1], ![26, -44, 76, 2], ![27, -32, 81, 1], ![37, -48, 74, 1],
          ![42, 0, 84, 21], ![32, -58, 69, 1], ![70, -48, 70, 2], ![41, -66, 64, 1],
          ![35, -34, 80, 1], ![112, 0, 64, 16], ![31, -32, 81, 1], ![42, -57, 69, 3],
          ![59, -64, 64, 1], ![31, -49, 74, 1], ![36, -44, 76, 2], ![42, -48, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block060_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 60
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block061Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -47, 75, 1], ![68, -58, 66, 2], ![49, -59, 68, 1], ![34, -55, 71, 1],
          ![36, -49, 74, 1], ![31, -57, 70, 1], ![60, 12, 84, 12], ![64, -73, 58, 1],
          ![0, 13, 91, 13], ![44, -56, 70, 2], ![21, -39, 79, 1], ![24, -39, 79, 1],
          ![34, -59, 69, 1], ![57, -75, 57, 3], ![64, -56, 68, 2], ![29, -50, 74, 1],
          ![42, -55, 71, 1], ![44, -60, 68, 2], ![41, -47, 75, 1], ![54, -59, 68, 1],
          ![34, -50, 74, 1], ![35, -52, 73, 1], ![36, -64, 66, 2], ![25, -42, 78, 1],
          ![9, 0, 90, 9], ![48, -32, 80, 4], ![38, -52, 73, 1], ![98, -63, 56, 7],
          ![30, -42, 78, 1], ![47, -55, 71, 1], ![92, -68, 56, 2], ![66, -30, 78, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block061_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 61
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block062Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, 11, 88, 11], ![48, -70, 62, 2], ![25, -49, 75, 1], ![26, -47, 76, 1],
          ![30, -49, 75, 1], ![43, -52, 73, 1], ![64, -76, 56, 4], ![42, -58, 70, 1],
          ![34, -53, 73, 1], ![42, -54, 72, 2], ![57, -57, 69, 3], ![17, -28, 84, 1],
          ![32, -57, 71, 1], ![21, -41, 79, 1], ![44, -54, 72, 2], ![26, -41, 79, 1],
          ![62, -43, 75, 1], ![42, -72, 60, 6], ![35, -64, 67, 1], ![20, -39, 80, 1],
          ![34, -43, 78, 1], ![25, -39, 80, 1], ![42, -74, 60, 2], ![25, -34, 82, 1],
          ![29, -48, 76, 1], ![4, 4, 92, 4], ![31, -54, 73, 1], ![24, -44, 78, 1],
          ![42, -24, 84, 3], ![35, -50, 75, 1], ![28, -48, 76, 2], ![35, -48, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block062_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 62
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 063 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block063Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![71, 0, 0, 71], ![32, -48, 76, 2], ![29, 29, 87, 29], ![36, -15, 87, 3],
          ![50, -62, 68, 1], ![95, -57, 57, 19], ![80, -72, 56, 8], ![31, -60, 70, 1],
          ![32, -37, 81, 1], ![54, -74, 60, 2], ![40, -58, 71, 1], ![44, -63, 68, 1],
          ![30, -40, 80, 1], ![24, -38, 81, 1], ![72, -78, 54, 6], ![44, -43, 78, 1],
          ![41, -60, 70, 1], ![30, -40, 80, 2], ![44, -58, 71, 1], ![40, -39, 80, 1],
          ![36, -67, 66, 1], ![57, -39, 78, 3], ![98, -28, 70, 14], ![34, -64, 68, 1],
          ![36, -64, 68, 1], ![24, -40, 80, 4], ![21, -31, 84, 1], ![40, -34, 82, 1],
          ![22, -25, 86, 1], ![19, -34, 83, 1], ![60, -68, 64, 2], ![29, -50, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block063_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 63
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block063Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 064 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block064Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -51, 75, 3], ![48, -56, 72, 2], ![38, -72, 63, 1], ![40, -40, 80, 1],
          ![34, -54, 74, 1], ![26, -44, 79, 1], ![44, -56, 72, 4], ![36, -45, 78, 3],
          ![59, -50, 74, 1], ![18, -26, 86, 2], ![31, -44, 79, 1], ![27, -42, 80, 1],
          ![35, -68, 66, 1], ![40, -38, 81, 1], ![42, -40, 80, 2], ![41, -54, 74, 1],
          ![31, -42, 80, 1], ![18, -20, 88, 2], ![81, -45, 72, 3], ![44, -68, 66, 1],
          ![42, -50, 76, 1], ![20, -30, 85, 1], ![38, -68, 66, 2], ![24, -45, 79, 1],
          ![36, -31, 84, 1], ![72, 0, 0, 72], ![29, -45, 79, 1], ![22, -43, 80, 1],
          ![41, -62, 70, 1], ![49, -70, 63, 7], ![44, -74, 62, 2], ![50, -68, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block064_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 64
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block064Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 065 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block065Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -57, 73, 1], ![64, -54, 72, 2], ![39, -34, 83, 1], ![32, -43, 80, 1],
          ![45, -84, 54, 3], ![72, -58, 69, 1], ![80, -56, 68, 4], ![27, -52, 76, 1],
          ![25, -48, 78, 1], ![22, -28, 86, 2], ![39, -40, 81, 1], ![60, -87, 51, 3],
          ![31, -56, 74, 1], ![35, -54, 75, 1], ![50, -40, 80, 2], ![52, -39, 78, 13],
          ![36, -56, 74, 1], ![60, -56, 72, 2], ![35, -58, 73, 1], ![51, -62, 70, 1],
          ![42, -63, 70, 1], ![27, -42, 81, 1], ![42, -30, 84, 6], ![64, -79, 58, 1],
          ![41, -56, 74, 1], ![68, -80, 56, 4], ![31, -42, 81, 1], ![40, -48, 78, 1],
          ![26, -49, 78, 1], ![36, -54, 75, 3], ![34, -60, 72, 2], ![17, -30, 86, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block065_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 65
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block065Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 066 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block066Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -53, 76, 1], ![38, -60, 72, 2], ![35, -55, 75, 1], ![36, -55, 75, 1],
          ![35, -64, 70, 1], ![43, -67, 68, 1], ![40, -72, 64, 4], ![34, -59, 73, 1],
          ![36, -60, 72, 3], ![62, -74, 62, 2], ![35, -69, 67, 1], ![30, -23, 88, 1],
          ![40, -69, 67, 1], ![36, -66, 69, 1], ![72, -38, 78, 2], ![42, -60, 72, 3],
          ![45, -64, 70, 1], ![44, 0, 88, 22], ![27, -48, 79, 1], ![73, 0, 0, 73],
          ![51, -56, 74, 1], ![45, -55, 75, 1], ![44, -64, 70, 2], ![35, -68, 68, 1],
          ![42, -49, 77, 7], ![76, -52, 72, 4], ![54, -36, 81, 9], ![52, -52, 76, 1],
          ![37, -58, 74, 1], ![52, -62, 71, 1], ![36, -54, 76, 2], ![40, -65, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block066_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 66
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block066Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 067 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block067Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -32, 86, 1], ![12, -18, 90, 6], ![40, -38, 83, 1], ![52, -43, 80, 1],
          ![42, -58, 74, 1], ![51, -66, 69, 1], ![64, -64, 64, 16], ![27, -32, 86, 1],
          ![26, -47, 80, 1], ![52, -64, 70, 2], ![31, -57, 75, 1], ![24, -45, 81, 1],
          ![78, -45, 75, 3], ![37, -55, 76, 1], ![48, -68, 68, 2], ![34, -59, 74, 1],
          ![27, -38, 84, 1], ![20, -38, 84, 2], ![51, -49, 78, 1], ![39, -36, 84, 3],
          ![54, -59, 73, 1], ![41, -57, 75, 1], ![72, -60, 70, 2], ![42, -57, 75, 1],
          ![32, -38, 84, 1], ![80, -52, 72, 4], ![27, -50, 79, 1], ![44, -55, 76, 1],
          ![27, -48, 80, 1], ![32, -50, 79, 1], ![36, -36, 84, 6], ![84, -35, 77, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block067_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 67
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block067Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 068 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block068Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -48, 80, 1], ![22, -28, 88, 2], ![42, -68, 69, 1], ![25, -44, 82, 1],
          ![38, -52, 78, 1], ![57, -87, 54, 3], ![64, -40, 80, 4], ![30, -44, 82, 1],
          ![37, -60, 74, 1], ![24, -44, 82, 2], ![49, -55, 76, 1], ![60, -68, 68, 1],
          ![36, -67, 70, 1], ![59, -63, 71, 1], ![74, 0, 0, 74], ![30, -53, 78, 1],
          ![30, -39, 84, 3], ![40, -38, 84, 2], ![47, -65, 71, 1], ![32, -57, 76, 1],
          ![119, 0, 68, 17], ![43, -62, 73, 1], ![54, -50, 78, 2], ![48, -51, 78, 3],
          ![56, -45, 80, 1], ![40, -24, 88, 8], ![39, -53, 78, 1], ![24, -43, 83, 1],
          ![40, -53, 78, 1], ![71, -52, 75, 1], ![48, -70, 68, 2], ![32, -35, 86, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block068_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 68
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block068Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 069 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block069Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -43, 83, 1], ![42, -64, 72, 2], ![51, -51, 78, 3], ![26, -41, 84, 1],
          ![26, -50, 80, 1], ![55, -38, 83, 1], ![28, -40, 84, 4], ![34, -54, 78, 1],
          ![47, -38, 84, 1], ![42, -72, 66, 6], ![57, -55, 76, 1], ![35, -58, 76, 1],
          ![42, -47, 81, 1], ![31, -60, 75, 1], ![32, -50, 80, 2], ![68, -47, 78, 1],
          ![39, -58, 76, 1], ![32, -58, 76, 2], ![99, -55, 66, 11], ![36, -67, 71, 1],
          ![30, -54, 78, 3], ![49, -53, 78, 1], ![38, -58, 76, 2], ![41, -50, 80, 1],
          ![42, -67, 71, 1], ![48, -48, 80, 4], ![84, -70, 63, 7], ![36, -45, 81, 9],
          ![45, -58, 76, 1], ![26, -40, 85, 1], ![22, -32, 88, 2], ![46, -54, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block069_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 69
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block069Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 070 of representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block070Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![46, -37, 85, 1], ![24, -26, 90, 2], ![30, -40, 85, 1], ![20, -38, 86, 1],
          ![16, -27, 90, 1], ![45, -69, 70, 1], ![48, -60, 72, 12], ![49, -58, 76, 1],
          ![20, -33, 88, 1], ![22, -38, 86, 2], ![51, -67, 71, 1], ![24, -33, 88, 1],
          ![30, -38, 86, 1], ![45, -60, 75, 3], ![40, -66, 72, 2], ![31, -52, 80, 1],
          ![32, -52, 80, 1], ![60, -56, 76, 2], ![32, -50, 81, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block070_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code 70
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block070Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Witnesses :
    Fin 71 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block007Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block016Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block025Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block034Witnesses])))
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block043Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block052Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block056Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block058Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block059Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block060Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block061Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block062Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block063Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block064Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block065Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block066Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block067Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block068Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block069Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block070Witnesses])))

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150_checked :
    ∀ b : Fin 71,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block059_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block060_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block061_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block062_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block063_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block064_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block065_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block066_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block067_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block068_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block069_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Block070_checked

/-- The checked finite certificate for representative 150. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative150_checked

/-- Escalation code for representative 151. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 8)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 151. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![3, -3, -2, 1], ![3, 0, 0, 3], ![1, 2, 4, 1],
          ![7, -3, 2, 1], ![4, 0, 0, 4], ![6, -2, 4, 1], ![2, -2, 5, 1], ![6, -6, -4, 2],
          ![5, -7, 2, 1], ![5, -4, 5, 1], ![5, -6, 4, 1], ![2, -1, 7, 1], ![6, 0, 0, 6],
          ![5, -2, 7, 1], ![1, 0, 8, 1], ![2, 4, 8, 2], ![11, -7, 4, 1], ![7, 0, 0, 7],
          ![7, -8, 5, 1], ![9, -9, -6, 3], ![14, -6, 4, 2], ![10, 0, 8, 1],
          ![3, -3, 9, 1], ![8, 0, 0, 8], ![7, -11, 4, 1], ![2, -2, 10, 1], ![9, -6, 8, 1],
          ![13, -3, 8, 1], ![12, -4, 8, 2], ![6, -8, 8, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 151. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![4, -4, 10, 2], ![11, -15, 0, 1], ![10, -4, 10, 1], ![6, -8, 9, 1],
          ![16, -13, 3, 1], ![12, -12, -8, 4], ![3, 6, 12, 3], ![2, -3, 12, 1],
          ![10, -14, 4, 2], ![9, -11, 8, 1], ![3, -1, 13, 1], ![6, 0, 13, 1],
          ![13, -11, 8, 1], ![10, -8, 10, 2], ![5, -6, 12, 1], ![11, 0, 0, 11],
          ![10, -12, 8, 2], ![21, -9, 6, 3], ![5, -5, 13, 1], ![11, -12, 9, 1],
          ![3, -3, 14, 1], ![4, -2, 14, 2], ![8, -6, 13, 1], ![7, -12, 10, 1],
          ![12, 0, 0, 12], ![17, -3, 12, 1], ![10, -15, 8, 1], ![6, -8, 13, 1],
          ![16, -13, 9, 1], ![10, -4, 14, 2], ![5, -4, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 151. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -7, 14, 1], ![2, 0, 16, 2], ![6, -5, 15, 1], ![13, 0, 0, 13], ![18, -6, 12, 3],
          ![10, -5, 15, 1], ![4, 8, 16, 4], ![3, 0, 17, 1], ![7, -7, 15, 1],
          ![22, -14, 8, 2], ![15, -15, 10, 1], ![6, -6, 15, 3], ![16, -10, 13, 1],
          ![17, -7, 14, 1], ![14, 0, 0, 14], ![12, -8, 15, 1], ![10, -11, 14, 1],
          ![14, -16, 10, 2], ![12, -1, 17, 1], ![7, -12, 14, 1], ![10, -10, 15, 1],
          ![3, -3, 18, 1], ![18, -18, -12, 6], ![12, -18, 10, 1], ![5, -7, 17, 1],
          ![28, -12, 8, 4], ![2, -1, 19, 1], ![7, -12, 15, 1], ![7, -8, 17, 1],
          ![15, -21, 6, 3], ![20, 0, 16, 2], ![8, -6, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 151. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -13, 15, 1], ![6, -6, 18, 2], ![12, -13, 15, 1], ![11, -20, 10, 1],
          ![8, -10, 17, 1], ![23, -15, 12, 1], ![16, 0, 0, 16], ![5, -6, 19, 1],
          ![15, -12, 15, 3], ![14, -22, 8, 2], ![7, -3, 20, 1], ![7, -7, 19, 1],
          ![11, -18, 13, 1], ![22, -21, 9, 1], ![4, -4, 20, 2], ![15, -18, 12, 3],
          ![13, -12, 17, 1], ![18, -12, 16, 2], ![9, -11, 18, 1], ![17, 0, 0, 17],
          ![11, -18, 14, 1], ![21, -21, -14, 7], ![26, -6, 16, 2], ![16, -18, 14, 1],
          ![3, -5, 21, 1], ![24, -8, 16, 4], ![6, -3, 21, 3], ![7, -11, 19, 1],
          ![23, -10, 17, 1], ![22, -1, 19, 1], ![12, -16, 16, 2], ![13, -22, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 151. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -12, 19, 1], ![18, 0, 0, 18], ![17, -7, 20, 1], ![12, -16, 17, 1],
          ![21, -8, 19, 1], ![8, -13, 19, 1], ![8, -8, 20, 4], ![7, -6, 22, 1],
          ![13, -13, 19, 1], ![22, -30, 0, 2], ![5, -7, 22, 1], ![8, -7, 22, 1],
          ![15, -6, 21, 3], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 151. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Witnesses :
    Fin 5 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block004Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151_checked :
    ∀ b : Fin 5,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Block004_checked

/-- The checked finite certificate for representative 151. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative151_checked

/-- Escalation code for representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (3, 4, 9)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 0, 0, 1], ![2, 0, 0, 2], ![3, -1, 2, 1], ![3, 0, 0, 3], ![6, -2, 2, 1],
          ![5, -5, 1, 1], ![4, 0, 0, 4], ![2, 3, 5, 1], ![4, -5, 3, 1], ![6, -2, 4, 2],
          ![5, -6, 3, 1], ![5, 0, 6, 1], ![4, -7, 3, 1], ![5, -5, 5, 1], ![6, 0, 0, 6],
          ![6, -4, 6, 1], ![0, 1, 8, 1], ![12, -4, 4, 2], ![4, -4, 7, 1], ![7, 0, 0, 7],
          ![10, -5, 6, 1], ![9, -3, 6, 3], ![10, -10, 2, 2], ![9, -2, 8, 1],
          ![4, -5, 8, 1], ![8, 0, 0, 8], ![6, -10, 5, 1], ![7, -6, 8, 1], ![2, -2, 10, 1],
          ![11, -9, 6, 1], ![4, 6, 10, 2], ![10, -10, 6, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 0, 0, 9], ![8, -10, 6, 2], ![5, -5, 10, 1], ![11, -2, 10, 1], ![10, -4, 10, 1],
          ![4, -4, 11, 1], ![12, -4, 8, 4], ![18, -6, 6, 3], ![6, -5, 11, 1],
          ![10, -12, 6, 2], ![5, -6, 11, 1], ![4, -4, 12, 1], ![6, -4, 12, 1],
          ![5, -9, 10, 1], ![10, 0, 12, 2], ![10, -9, 10, 1], ![11, 0, 0, 11],
          ![8, -14, 6, 2], ![15, -15, 3, 3], ![6, -9, 11, 1], ![4, -5, 13, 1],
          ![7, -5, 13, 1], ![10, -10, 10, 2], ![10, -14, 8, 1], ![12, -7, 12, 1],
          ![12, 0, 0, 12], ![10, -6, 13, 1], ![12, -12, 10, 1], ![10, -11, 11, 1],
          ![7, -13, 10, 1], ![12, -8, 12, 2], ![12, -13, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -9, 12, 1], ![0, 2, 16, 2], ![9, -11, 12, 1], ![13, 0, 0, 13], ![6, 9, 15, 3],
          ![9, -10, 13, 1], ![24, -8, 8, 4], ![11, -12, 12, 1], ![4, -4, 16, 1],
          ![8, -8, 14, 2], ![14, -10, 13, 1], ![12, -15, 9, 3], ![16, -15, 10, 1],
          ![9, -12, 13, 1], ![14, 0, 0, 14], ![9, -14, 12, 1], ![11, -14, 12, 1],
          ![20, -10, 12, 2], ![11, -17, 10, 1], ![12, -6, 16, 1], ![16, -7, 15, 1],
          ![10, -10, 15, 1], ![18, -6, 12, 6], ![10, 1, 18, 1], ![6, -9, 16, 1],
          ![20, -20, 4, 4], ![7, -7, 17, 1], ![13, -16, 12, 1], ![6, -10, 16, 1],
          ![15, -18, 9, 3], ![18, -4, 16, 2], ![5, -6, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -6, 18, 1], ![8, -10, 16, 2], ![9, -9, 17, 1], ![12, -13, 15, 1],
          ![11, -20, 10, 1], ![17, -12, 15, 1], ![16, 0, 0, 16], ![14, -9, 17, 1],
          ![15, 0, 18, 3], ![12, -20, 10, 2], ![5, -9, 18, 1], ![22, -15, 13, 1],
          ![4, -7, 19, 1], ![13, -11, 17, 1], ![14, -12, 16, 2], ![12, -21, 9, 3],
          ![11, -14, 16, 1], ![4, -4, 20, 2], ![15, -9, 18, 1], ![17, 0, 0, 17],
          ![10, -11, 18, 1], ![21, -7, 14, 7], ![22, -18, 12, 2], ![20, -15, 15, 1],
          ![9, -12, 18, 1], ![8, 12, 20, 4], ![15, -15, 15, 3], ![12, -16, 16, 1],
          ![14, -12, 18, 1], ![5, -6, 21, 1], ![20, -20, 12, 2], ![4, 5, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -9, 20, 1], ![18, 0, 0, 18], ![9, -12, 19, 1], ![11, -2, 22, 1],
          ![10, -10, 20, 1], ![13, -16, 17, 1], ![16, -20, 12, 4], ![11, -4, 22, 1],
          ![4, -6, 22, 1], ![10, -10, 20, 2], ![11, -17, 17, 1], ![16, -10, 20, 1],
          ![18, -12, 18, 3], ![6, -10, 21, 1], ![22, -4, 20, 2], ![14, -9, 21, 1],
          ![19, 0, 0, 19], ![20, -8, 20, 2], ![7, -11, 21, 1], ![0, 3, 24, 3],
          ![6, -9, 22, 1], ![9, -9, 22, 1], ![8, -8, 22, 2], ![10, -14, 20, 1],
          ![14, -19, 17, 1], ![24, -8, 16, 8], ![1, 0, 25, 1], ![15, -14, 20, 1],
          ![22, -16, 18, 1], ![11, -15, 20, 1], ![36, -12, 12, 6], ![14, -7, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -17, 19, 1], ![12, -10, 22, 2], ![9, -14, 21, 1], ![4, -7, 24, 1],
          ![11, -12, 22, 1], ![12, -12, 21, 3], ![20, -24, 12, 4], ![26, -20, 16, 1],
          ![10, -15, 21, 1], ![10, -12, 22, 2], ![14, -10, 23, 1], ![17, -20, 18, 1],
          ![12, -11, 23, 1], ![11, -5, 25, 1], ![8, -8, 24, 2], ![12, -21, 18, 1],
          ![21, 0, 0, 21], ![12, -8, 24, 2], ![17, -21, 18, 1], ![16, -14, 22, 1],
          ![17, -18, 20, 1], ![5, -5, 26, 1], ![10, -18, 20, 2], ![30, -15, 18, 3],
          ![19, -14, 22, 1], ![20, 0, 24, 4], ![10, -14, 23, 1], ![9, -12, 24, 1],
          ![14, -16, 22, 1], ![6, -10, 25, 1], ![20, -18, 20, 2], ![15, -20, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -20, 20, 1], ![22, 0, 0, 22], ![27, -9, 18, 9], ![14, -19, 21, 1],
          ![16, -17, 22, 1], ![17, -17, 22, 1], ![16, -28, 12, 4], ![15, -24, 18, 1],
          ![27, -18, 20, 1], ![30, -30, 6, 6], ![12, -12, 25, 1], ![20, -24, 18, 1],
          ![10, -10, 26, 1], ![7, -13, 25, 1], ![12, -18, 22, 2], ![14, -19, 22, 1],
          ![4, -5, 28, 1], ![8, -10, 26, 2], ![15, -21, 21, 1], ![23, 0, 0, 23],
          ![27, -6, 24, 3], ![17, -13, 25, 1], ![14, -10, 26, 2], ![42, -14, 14, 7],
          ![4, -7, 28, 1], ![20, -20, 20, 4], ![11, -15, 25, 1], ![12, -15, 24, 3],
          ![30, -20, 20, 1], ![13, -21, 22, 1], ![20, -28, 16, 2], ![20, -11, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -7, 28, 1], ![24, -14, 24, 2], ![12, -20, 23, 1], ![10, -9, 28, 1],
          ![14, -14, 26, 1], ![12, -12, 27, 1], ![24, 0, 0, 24], ![10, -15, 26, 1],
          ![16, -30, 16, 1], ![20, -12, 26, 2], ![16, -24, 21, 1], ![19, -14, 26, 1],
          ![16, -15, 26, 1], ![18, -30, 15, 3], ![24, -24, 20, 2], ![21, -14, 26, 1],
          ![20, -21, 23, 1], ![20, -22, 22, 2], ![14, -22, 23, 1], ![17, -16, 26, 1],
          ![22, -17, 25, 1], ![17, -11, 28, 1], ![14, -26, 20, 2], ![24, -11, 27, 1],
          ![21, -18, 24, 3], ![24, -16, 24, 4], ![22, -18, 25, 1], ![21, -24, 22, 1],
          ![22, -16, 26, 1], ![13, -16, 27, 1], ![24, -26, 20, 2], ![6, -6, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -24, 22, 1], ![28, -18, 24, 2], ![11, 1, 32, 1], ![12, -17, 27, 1],
          ![14, -19, 26, 1], ![21, -20, 25, 1], ![0, 4, 32, 4], ![14, -26, 22, 1],
          ![4, -4, 32, 1], ![18, -22, 24, 2], ![33, -27, 18, 3], ![12, -16, 28, 1],
          ![15, -20, 26, 1], ![19, -15, 28, 1], ![26, 0, 0, 26], ![7, -12, 30, 1],
          ![17, -16, 28, 1], ![12, 18, 30, 6], ![35, -35, 7, 7], ![14, -17, 28, 1],
          ![16, -19, 27, 1], ![7, -13, 30, 1], ![18, -20, 26, 2], ![12, -13, 30, 1],
          ![17, -12, 30, 1], ![48, -16, 16, 8], ![22, -26, 23, 1], ![25, -20, 26, 1],
          ![30, -30, 18, 3], ![17, -13, 30, 1], ![22, -24, 24, 2], ![21, -2, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -19, 28, 1], ![8, -8, 32, 2], ![33, -11, 22, 11], ![27, 0, 0, 27],
          ![16, -29, 22, 1], ![19, -29, 22, 1], ![16, -16, 28, 4], ![16, -25, 25, 1],
          ![12, -20, 28, 1], ![28, -20, 26, 2], ![9, -11, 32, 1], ![17, -20, 28, 1],
          ![14, -24, 26, 1], ![19, -27, 24, 1], ![24, -30, 18, 6], ![7, -12, 32, 1],
          ![12, -21, 28, 1], ![32, -30, 20, 2], ![22, -22, 27, 1], ![20, -29, 23, 1],
          ![16, -17, 30, 1], ![15, -15, 30, 3], ![18, -24, 26, 2], ![16, -15, 31, 1],
          ![12, -18, 30, 1], ![28, 0, 0, 28], ![12, -16, 31, 1], ![10, -11, 33, 1],
          ![9, -14, 32, 1], ![21, -27, 25, 1], ![18, -28, 24, 2], ![10, -19, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -6, 30, 3], ![22, -28, 24, 2], ![40, -20, 25, 1], ![17, -32, 22, 1],
          ![22, -26, 26, 1], ![24, -24, 27, 1], ![40, -20, 24, 4], ![30, -12, 30, 3],
          ![36, -32, 20, 1], ![22, -34, 20, 2], ![27, -17, 30, 1], ![13, -16, 32, 1],
          ![14, -16, 32, 1], ![14, -26, 27, 1], ![24, -12, 32, 2], ![20, -29, 25, 1],
          ![29, 0, 0, 29], ![32, -14, 30, 2], ![12, -12, 33, 3], ![14, -25, 28, 1],
          ![5, -6, 36, 1], ![25, -29, 25, 1], ![20, -20, 30, 2], ![16, -27, 27, 1],
          ![12, -22, 30, 1], ![36, -12, 24, 12], ![16, -20, 31, 1], ![38, -21, 27, 1],
          ![16, -29, 26, 1], ![19, -29, 26, 1], ![20, 2, 36, 2], ![21, -22, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -21, 31, 1], ![12, -18, 32, 2], ![9, -17, 33, 1], ![16, -19, 32, 1],
          ![54, -18, 18, 9], ![12, -12, 35, 1], ![40, -40, 8, 8], ![25, -26, 28, 1],
          ![20, -30, 26, 1], ![14, -14, 34, 2], ![19, -17, 33, 1], ![18, -15, 33, 3],
          ![9, -2, 38, 1], ![17, -32, 25, 1], ![26, -32, 24, 2], ![26, -30, 26, 1],
          ![10, -11, 36, 1], ![12, -20, 32, 2], ![32, -36, 21, 1], ![24, -36, 22, 1],
          ![14, 21, 35, 7], ![15, -11, 36, 1], ![30, -36, 18, 6], ![10, -15, 35, 1],
          ![32, -26, 28, 1], ![36, -8, 32, 4], ![12, -20, 33, 1], ![16, -22, 32, 1],
          ![17, -22, 32, 1], ![15, -18, 33, 3], ![10, -12, 36, 2], ![16, -9, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 0, 0, 31], ![14, -12, 36, 2], ![9, -11, 37, 1], ![11, -14, 36, 1],
          ![34, -36, 22, 1], ![17, -21, 33, 1], ![16, -20, 32, 4], ![16, -27, 30, 1],
          ![12, -12, 36, 3], ![18, -18, 34, 2], ![11, -15, 36, 1], ![24, -30, 28, 1],
          ![14, -24, 32, 1], ![15, -15, 36, 1], ![24, -26, 30, 2], ![18, -12, 36, 3],
          ![27, -30, 28, 1], ![22, -40, 20, 2], ![17, -18, 35, 1], ![22, -31, 28, 1],
          ![15, -16, 36, 1], ![39, -13, 26, 13], ![34, -24, 30, 2], ![12, -11, 38, 1],
          ![24, -14, 36, 1], ![32, 0, 0, 32], ![15, -27, 30, 3], ![28, -35, 21, 7],
          ![19, -32, 28, 1], ![31, -35, 25, 1], ![28, -18, 34, 2], ![14, -26, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -32, 28, 1], ![30, 0, 36, 6], ![20, -24, 33, 1], ![26, -15, 36, 1],
          ![26, -35, 26, 1], ![13, -16, 37, 1], ![24, -40, 20, 4], ![14, -25, 33, 1],
          ![20, -30, 30, 1], ![10, -18, 36, 2], ![17, -27, 32, 1], ![16, -19, 36, 1],
          ![30, -27, 30, 3], ![21, -27, 32, 1], ![44, -30, 26, 2], ![16, -17, 37, 1],
          ![28, -26, 32, 1], ![8, -14, 38, 2], ![17, -26, 33, 1], ![33, 0, 0, 33],
          ![34, -32, 28, 1], ![22, -38, 25, 1], ![26, -22, 34, 2], ![10, -16, 38, 1],
          ![12, -16, 38, 1], ![28, -24, 32, 4], ![21, -30, 31, 1], ![14, -27, 33, 1],
          ![16, -5, 41, 1], ![19, -27, 33, 1], ![24, -42, 18, 6], ![22, -32, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -21, 36, 1], ![22, -28, 32, 2], ![19, -19, 37, 1], ![24, -27, 33, 1],
          ![20, -31, 31, 1], ![45, -45, 9, 9], ![8, -8, 40, 4], ![10, 1, 43, 1],
          ![26, -29, 32, 1], ![30, -18, 36, 2], ![6, -10, 41, 1], ![12, -13, 40, 1],
          ![22, -36, 28, 1], ![13, -21, 37, 1], ![34, 0, 0, 34], ![10, -19, 38, 1],
          ![18, -27, 33, 3], ![20, -22, 36, 2], ![19, -21, 37, 1], ![12, -11, 41, 1],
          ![26, -39, 26, 1], ![19, -31, 32, 1], ![42, -14, 28, 14], ![12, -15, 39, 3],
          ![12, -20, 38, 1], ![44, -36, 24, 4], ![9, -9, 42, 1], ![17, -20, 38, 1],
          ![30, -16, 38, 1], ![21, -22, 37, 1], ![40, -30, 30, 2], ![14, -9, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -25, 36, 1], ![18, -24, 36, 2], ![21, -15, 39, 3], ![20, -25, 36, 1],
          ![26, -24, 36, 1], ![9, -14, 41, 1], ![16, 24, 40, 8], ![20, -21, 38, 1],
          ![12, -17, 40, 1], ![30, -30, 30, 6], ![16, -24, 37, 1], ![16, -17, 40, 1],
          ![26, -27, 35, 1], ![11, -15, 41, 1], ![24, -32, 32, 2], ![22, -26, 36, 1],
          ![12, -18, 40, 1], ![28, -24, 36, 2], ![42, -26, 33, 1], ![16, -12, 42, 1],
          ![30, -42, 24, 3], ![12, -16, 41, 1], ![10, -12, 42, 2], ![26, -35, 31, 1],
          ![10, -19, 40, 1], ![40, -40, 24, 4], ![15, -19, 40, 1], ![36, -21, 36, 3],
          ![22, -18, 40, 1], ![35, -42, 21, 7], ![8, 10, 46, 2], ![30, -26, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -19, 40, 1], ![20, -18, 40, 2], ![9, -12, 43, 1], ![16, -20, 40, 1],
          ![32, -21, 38, 1], ![31, -37, 30, 1], ![36, 0, 0, 36], ![14, -25, 38, 1],
          ![16, -27, 37, 1], ![18, -24, 38, 2], ![19, -25, 38, 1], ![13, -16, 42, 1],
          ![14, -16, 42, 1], ![30, -18, 39, 3], ![22, -4, 44, 2], ![22, -11, 43, 1],
          ![16, -19, 41, 1], ![20, -20, 40, 2], ![11, -17, 42, 1], ![12, -22, 40, 1],
          ![66, -22, 22, 11], ![27, -27, 37, 1], ![26, -32, 34, 2], ![21, -30, 36, 1],
          ![36, -36, 30, 3], ![32, -40, 24, 8], ![21, -32, 35, 1], ![24, -42, 28, 1],
          ![14, -27, 38, 1], ![20, -20, 41, 1], ![22, -8, 44, 2], ![30, -33, 33, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -26, 38, 1], ![8, -12, 44, 2], ![17, -21, 41, 1], ![37, 0, 0, 37],
          ![14, -19, 42, 1], ![17, -16, 43, 1], ![20, -20, 40, 4], ![15, -24, 40, 1],
          ![31, -30, 36, 1], ![22, -34, 34, 2], ![21, -39, 30, 3], ![20, -24, 40, 1],
          ![24, -15, 43, 1], ![29, -29, 37, 1], ![32, -20, 40, 2], ![38, -36, 32, 1],
          ![30, -31, 36, 1], ![36, -24, 36, 6], ![15, -29, 38, 1], ![25, -24, 40, 1],
          ![20, -29, 38, 1], ![13, -21, 42, 1], ![12, -20, 42, 2], ![12, -13, 45, 1],
          ![35, 0, 42, 7], ![44, -8, 40, 4], ![19, -21, 42, 1], ![26, -39, 32, 1],
          ![36, -39, 30, 3], ![16, -24, 41, 1], ![28, -18, 42, 2], ![30, -24, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -22, 42, 1], ![38, 0, 0, 38], ![12, -20, 43, 1], ![42, -27, 36, 3],
          ![30, -29, 38, 1], ![17, -20, 43, 1], ![40, -16, 40, 4], ![16, -25, 41, 1],
          ![24, -34, 36, 1], ![14, -22, 42, 2], ![21, -27, 40, 1], ![12, -21, 43, 1],
          ![22, -31, 38, 1], ![25, -39, 33, 1], ![0, 6, 48, 6], ![29, -34, 36, 1],
          ![20, -15, 45, 1], ![12, -18, 44, 2], ![17, -26, 41, 1], ![16, -24, 42, 1],
          ![26, -25, 41, 1], ![27, -33, 36, 3], ![18, -18, 44, 2], ![14, -14, 46, 1],
          ![21, -24, 42, 1], ![16, -16, 44, 4], ![21, -34, 37, 1], ![26, -37, 35, 1],
          ![10, -15, 46, 1], ![31, -27, 40, 1], ![20, -28, 40, 2], ![28, -49, 21, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 0, 0, 39], ![28, -38, 34, 2], ![17, -18, 45, 1], ![40, -24, 40, 1],
          ![10, -16, 46, 1], ![22, -38, 35, 1], ![48, -16, 32, 16], ![18, 27, 45, 9],
          ![16, -30, 40, 1], ![2, 0, 50, 2], ![22, -18, 45, 1], ![36, -35, 36, 1],
          ![14, -22, 44, 1], ![20, -24, 43, 1], ![30, -28, 40, 2], ![25, -30, 40, 1],
          ![19, -22, 44, 1], ![44, -32, 36, 2], ![27, -30, 39, 3], ![14, -25, 43, 1],
          ![35, -36, 36, 1], ![21, -29, 41, 1], ![22, -30, 40, 2], ![22, -27, 42, 1],
          ![24, -22, 44, 1], ![72, -24, 24, 12], ![28, -36, 37, 1], ![31, -30, 40, 1],
          ![22, -35, 38, 1], ![13, -16, 47, 1], ![28, -14, 46, 2], ![14, -19, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -32, 40, 1], ![28, -34, 38, 2], ![29, -29, 41, 1], ![29, -44, 32, 1],
          ![33, -36, 36, 3], ![17, -22, 45, 1], ![24, -20, 44, 4], ![11, -20, 46, 1],
          ![20, -36, 38, 1], ![18, -28, 42, 2], ![17, -31, 41, 1], ![12, -12, 48, 3],
          ![32, -27, 42, 1], ![29, -39, 36, 1], ![8, -14, 48, 2], ![24, -29, 42, 1],
          ![21, -20, 46, 1], ![22, -24, 44, 2], ![15, -21, 46, 1], ![32, -32, 40, 1],
          ![10, -16, 48, 1], ![19, -37, 38, 1], ![24, -24, 42, 6], ![14, -19, 47, 1],
          ![25, -20, 46, 1], ![40, -48, 24, 8], ![35, -35, 35, 7], ![22, -15, 48, 1],
          ![30, -40, 36, 1], ![42, -30, 39, 3], ![52, -40, 32, 2], ![47, -36, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 0, 0, 41], ![20, -30, 42, 2], ![15, -25, 45, 1], ![22, -41, 36, 1],
          ![50, -45, 30, 1], ![55, -55, 11, 11], ![20, -24, 44, 4], ![34, -37, 38, 1],
          ![36, -45, 27, 9], ![28, -20, 46, 2], ![25, -35, 40, 1], ![26, -35, 40, 1],
          ![28, -31, 42, 1], ![25, -25, 45, 1], ![34, -40, 36, 2], ![48, -45, 30, 3],
          ![16, -24, 46, 1], ![24, -22, 46, 2], ![29, -27, 44, 1], ![40, -40, 36, 1],
          ![26, -32, 42, 1], ![51, -17, 34, 17], ![22, -10, 50, 2], ![14, -17, 49, 1],
          ![16, -27, 45, 1], ![16, -16, 48, 4], ![27, -36, 39, 3], ![17, -20, 48, 1],
          ![28, -41, 37, 1], ![21, -35, 41, 1], ![24, -42, 36, 2], ![22, -40, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 38, 1], ![42, 0, 0, 42], ![45, -51, 28, 1], ![26, -27, 45, 1],
          ![34, -19, 47, 1], ![25, -25, 46, 1], ![24, -16, 48, 4], ![21, -34, 42, 1],
          ![20, -26, 46, 1], ![34, -42, 36, 2], ![20, -36, 41, 1], ![22, -21, 48, 1],
          ![27, -42, 36, 3], ![25, -36, 41, 1], ![32, -28, 44, 2], ![22, -38, 40, 1],
          ![19, -22, 48, 1], ![34, -36, 40, 2], ![24, -24, 47, 1], ![33, -42, 36, 3],
          ![30, -41, 38, 1], ![13, -11, 52, 1], ![10, -10, 52, 2], ![10, -15, 51, 1],
          ![12, -18, 50, 1], ![20, -36, 40, 4], ![21, -17, 50, 1], ![32, -38, 40, 1],
          ![19, -32, 44, 1], ![14, -26, 47, 1], ![60, -30, 36, 6], ![10, -9, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -32, 44, 1], ![38, -28, 44, 2], ![25, -34, 43, 1], ![43, 0, 0, 43],
          ![22, -18, 50, 1], ![33, -51, 30, 3], ![40, 0, 48, 8], ![78, -26, 26, 13],
          ![28, -36, 42, 1], ![20, -28, 46, 2], ![21, -29, 46, 1], ![14, -25, 48, 1],
          ![22, -35, 43, 1], ![45, -21, 46, 1], ![18, -24, 48, 2], ![22, -37, 42, 1],
          ![36, -18, 48, 3], ![28, -32, 44, 2], ![15, -11, 53, 1], ![16, -30, 46, 1],
          ![26, -27, 47, 1], ![21, -32, 45, 1], ![12, -20, 50, 2], ![48, -21, 45, 3],
          ![28, -11, 52, 1], ![40, -36, 40, 4], ![29, -39, 41, 1], ![25, -44, 38, 1],
          ![42, -28, 42, 7], ![31, -39, 41, 1], ![30, -40, 40, 2], ![34, -35, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -29, 47, 1], ![32, -40, 40, 2], ![30, -30, 45, 3], ![12, -17, 52, 1],
          ![30, -30, 46, 1], ![49, -30, 43, 1], ![44, 0, 0, 44], ![22, -22, 50, 1],
          ![24, -37, 43, 1], ![54, -18, 36, 18], ![44, -44, 37, 1], ![27, -42, 40, 1],
          ![24, -39, 42, 1], ![21, -20, 51, 1], ![28, -38, 42, 2], ![30, -31, 46, 1],
          ![31, -42, 40, 1], ![32, -34, 44, 2], ![25, -34, 45, 1], ![40, -44, 38, 1],
          ![30, 3, 54, 3], ![11, -19, 52, 1], ![34, -34, 44, 2], ![30, -41, 41, 1],
          ![20, -24, 50, 1], ![32, -56, 24, 8], ![30, -34, 45, 1], ![18, -27, 48, 3],
          ![37, -42, 40, 1], ![19, -27, 49, 1], ![30, -48, 36, 2], ![16, -25, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -37, 44, 1], ![54, -36, 40, 2], ![37, -47, 37, 1], ![0, 7, 56, 7],
          ![28, -31, 47, 1], ![17, -32, 47, 1], ![60, -60, 12, 12], ![21, -34, 46, 1],
          ![25, -44, 40, 1], ![24, -24, 50, 2], ![25, -25, 50, 1], ![24, -30, 48, 1],
          ![26, -34, 46, 1], ![21, -21, 51, 3], ![40, -48, 36, 2], ![24, -17, 53, 1],
          ![27, -30, 48, 1], ![20, -20, 52, 2], ![17, -31, 48, 1], ![20, -31, 48, 1],
          ![20, -35, 46, 1], ![32, -56, 31, 1], ![14, -26, 50, 2], ![22, -37, 45, 1],
          ![39, -48, 36, 3], ![24, -36, 44, 4], ![12, -20, 53, 1], ![32, -30, 48, 1],
          ![22, -22, 52, 1], ![17, -20, 53, 1], ![28, -38, 44, 2], ![18, -30, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -41, 43, 1], ![8, -10, 56, 2], ![31, -37, 45, 1], ![24, -32, 48, 1],
          ![12, -21, 53, 1], ![22, -38, 45, 1], ![16, -20, 52, 4], ![27, -36, 46, 1],
          ![36, -42, 42, 1], ![30, -42, 42, 2], ![45, -54, 27, 9], ![29, -32, 48, 1],
          ![19, -24, 52, 1], ![15, -29, 50, 1], ![46, 0, 0, 46], ![20, -29, 50, 1],
          ![32, -36, 46, 1], ![54, -12, 48, 6], ![25, -14, 55, 1], ![20, -39, 45, 1],
          ![16, -9, 57, 1], ![25, -39, 45, 1], ![34, -26, 50, 2], ![26, -44, 42, 1],
          ![26, -47, 40, 1], ![28, -20, 52, 4], ![30, -26, 51, 1], ![20, -30, 50, 1],
          ![15, -18, 54, 3], ![24, -36, 47, 1], ![84, -28, 28, 14], ![14, -26, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -31, 48, 1], ![8, -14, 56, 2], ![57, -19, 38, 19], ![21, -18, 54, 3],
          ![31, -24, 52, 1], ![29, -32, 49, 1], ![40, -40, 40, 8], ![10, -19, 55, 1],
          ![16, -29, 51, 1], ![22, -30, 50, 2], ![22, -18, 55, 1], ![16, -27, 52, 1],
          ![29, -42, 44, 1], ![27, -35, 48, 1], ![24, -30, 48, 6], ![14, -25, 53, 1],
          ![22, -27, 52, 1], ![60, -40, 40, 2], ![19, -25, 53, 1], ![47, 0, 0, 47],
          ![34, -42, 44, 1], ![27, -27, 51, 3], ![26, -42, 44, 2], ![10, -11, 58, 1],
          ![25, -36, 48, 1], ![40, -56, 32, 4], ![21, -20, 55, 1], ![21, -40, 46, 1],
          ![27, -32, 50, 1], ![26, -30, 51, 1], ![40, -22, 52, 2], ![30, -36, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -39, 45, 3], ![28, -14, 56, 2], ![26, -42, 45, 1], ![16, -29, 52, 1],
          ![22, -31, 51, 1], ![28, -28, 49, 7], ![48, -28, 48, 4], ![33, -60, 30, 3],
          ![34, -45, 43, 1], ![24, -40, 46, 2], ![19, -19, 56, 1], ![36, -29, 51, 1],
          ![35, -40, 46, 1], ![27, -41, 46, 1], ![20, -18, 56, 2], ![15, -20, 56, 1],
          ![22, -43, 45, 1], ![28, -28, 52, 2], ![51, -36, 45, 3], ![24, -19, 56, 1],
          ![32, -41, 46, 1], ![37, -27, 52, 1], ![24, -24, 54, 2], ![22, 33, 55, 11],
          ![12, -21, 56, 1], ![48, 0, 0, 48], ![35, -41, 46, 1], ![42, -45, 43, 1],
          ![20, -35, 50, 1], ![19, -37, 49, 1], ![20, -30, 52, 2], ![24, -37, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -39, 48, 1], ![32, -60, 32, 2], ![25, -39, 48, 1], ![16, -19, 57, 1],
          ![42, -27, 51, 3], ![29, -37, 49, 1], ![40, -24, 52, 4], ![30, -35, 50, 1],
          ![16, -25, 55, 1], ![32, -48, 42, 2], ![21, -34, 51, 1], ![45, 0, 54, 9],
          ![22, -32, 52, 1], ![49, -32, 49, 1], ![38, -28, 52, 2], ![22, -40, 48, 1],
          ![24, -40, 48, 1], ![32, -30, 52, 2], ![65, -65, 13, 13], ![20, -9, 60, 1],
          ![30, -45, 45, 1], ![26, -42, 47, 1], ![36, -60, 30, 6], ![20, -35, 51, 1],
          ![24, -47, 44, 1], ![48, -48, 40, 4], ![29, -30, 53, 1], ![22, -31, 53, 1],
          ![26, -37, 50, 1], ![15, -27, 54, 3], ![42, -28, 52, 2], ![16, -27, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 0, 0, 49], ![40, -42, 46, 2], ![27, -31, 53, 1], ![24, -24, 56, 1],
          ![22, -27, 55, 1], ![20, -36, 51, 1], ![40, -44, 44, 4], ![22, -38, 50, 1],
          ![66, -45, 39, 3], ![28, -44, 46, 2], ![24, -32, 53, 1], ![27, -38, 50, 1],
          ![28, -51, 42, 1], ![55, -29, 50, 1], ![34, -32, 52, 2], ![12, -21, 57, 3],
          ![15, -26, 56, 1], ![44, -34, 50, 2], ![29, -32, 53, 1], ![20, -26, 56, 1],
          ![31, -24, 56, 1], ![17, -21, 58, 1], ![34, -22, 56, 2], ![36, -45, 46, 1],
          ![16, -15, 60, 1], ![28, -52, 40, 4], ![39, -33, 51, 3], ![27, -46, 46, 1],
          ![22, -21, 58, 1], ![37, -50, 43, 1], ![48, -22, 54, 2], ![37, -38, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -46, 46, 1], ![42, -36, 48, 6], ![36, -44, 47, 1], ![24, -36, 52, 1],
          ![14, -9, 62, 1], ![25, -34, 53, 1], ![48, -32, 48, 8], ![70, -35, 42, 7],
          ![28, -36, 52, 1], ![44, -36, 50, 2], ![40, -36, 51, 1], ![32, -26, 56, 1],
          ![36, -63, 27, 9], ![14, -26, 57, 1], ![42, -48, 44, 2], ![42, -38, 50, 1],
          ![22, -37, 52, 1], ![44, -32, 52, 2], ![11, -15, 61, 1], ![33, -42, 48, 3],
          ![26, -39, 51, 1], ![27, -35, 53, 1], ![26, -32, 54, 2], ![11, -12, 62, 1],
          ![44, -55, 33, 11], ![48, -52, 40, 4], ![17, -27, 57, 1], ![24, -29, 56, 1],
          ![22, -18, 60, 1], ![20, -36, 53, 1], ![12, -12, 60, 6], ![14, -25, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -24, 58, 1], ![48, -48, 44, 2], ![25, -40, 51, 1], ![20, -30, 56, 1],
          ![22, -42, 50, 1], ![45, -27, 54, 3], ![56, -36, 48, 4], ![9, -14, 62, 1],
          ![34, -45, 48, 1], ![22, 2, 64, 2], ![41, -55, 41, 1], ![15, -26, 58, 1],
          ![17, -26, 58, 1], ![21, -39, 52, 1], ![24, -34, 54, 2], ![25, -46, 48, 1],
          ![51, 0, 0, 51], ![28, -38, 52, 2], ![32, -32, 55, 1], ![32, -27, 57, 1],
          ![22, -43, 50, 1], ![21, -29, 57, 1], ![42, -40, 50, 2], ![30, -33, 54, 3],
          ![36, -29, 56, 1], ![0, 8, 64, 8], ![40, -56, 41, 1], ![16, -22, 60, 1],
          ![32, -43, 50, 1], ![36, -32, 55, 1], ![28, -52, 44, 2], ![24, -27, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -47, 48, 1], ![8, -8, 64, 2], ![63, -21, 42, 21], ![32, -31, 56, 1],
          ![12, -17, 62, 1], ![16, -20, 61, 1], ![36, -44, 48, 4], ![16, -17, 62, 1],
          ![26, -49, 47, 1], ![66, -54, 36, 6], ![39, -39, 52, 1], ![49, -36, 52, 1],
          ![46, -47, 47, 1], ![19, -31, 57, 1], ![24, -32, 56, 2], ![34, -29, 57, 1],
          ![28, -41, 52, 1], ![30, -40, 52, 2], ![39, -47, 48, 1], ![42, -41, 51, 1],
          ![60, -45, 45, 3], ![25, -45, 50, 1], ![38, -30, 56, 2], ![22, -21, 61, 1],
          ![19, -34, 56, 1], ![52, 0, 0, 52], ![17, -32, 57, 1], ![27, -36, 54, 3],
          ![22, -42, 52, 1], ![29, -47, 49, 1], ![14, -24, 60, 2], ![36, -57, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 60, 1], ![34, -32, 56, 2], ![27, -21, 61, 1], ![24, -30, 58, 1],
          ![24, -15, 63, 1], ![10, -10, 65, 1], ![24, 36, 60, 12], ![24, -19, 62, 1],
          ![27, -30, 58, 1], ![70, -70, 14, 14], ![25, -41, 53, 1], ![26, -35, 56, 1],
          ![20, -31, 58, 1], ![45, -45, 45, 9], ![28, -34, 56, 2], ![30, -41, 53, 1],
          ![52, -46, 48, 1], ![32, -38, 54, 2], ![19, -21, 62, 1], ![32, -37, 55, 1],
          ![17, -6, 66, 1], ![22, -38, 55, 1], ![14, -26, 60, 2], ![26, -47, 50, 1],
          ![36, -48, 48, 3], ![36, -40, 52, 4], ![24, -24, 61, 1], ![44, -47, 49, 1],
          ![16, -25, 61, 1], ![29, -42, 53, 1], ![24, -26, 60, 2], ![42, -36, 54, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -44, 52, 1], ![34, -24, 60, 2], ![25, -46, 51, 1], ![53, 0, 0, 53],
          ![20, -39, 55, 1], ![30, -46, 51, 1], ![96, -32, 32, 16], ![34, -44, 52, 1],
          ![30, -51, 48, 1], ![44, -52, 46, 2], ![15, -18, 63, 3], ![36, -44, 52, 1],
          ![30, -39, 55, 1], ![22, -26, 61, 1], ![50, -40, 52, 2], ![14, -24, 62, 1],
          ![20, -29, 60, 1], ![60, -60, 36, 6], ![25, -26, 61, 1], ![20, -21, 63, 1],
          ![42, -11, 63, 1], ![25, -40, 55, 1], ![34, -26, 60, 2], ![41, -54, 46, 1],
          ![41, -44, 52, 1], ![44, -48, 48, 4], ![25, -44, 53, 1], ![16, -30, 60, 1],
          ![12, 15, 69, 3], ![30, -26, 61, 1], ![42, -4, 64, 2], ![46, -62, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -46, 52, 1], ![20, -38, 56, 2], ![21, -39, 56, 1], ![30, -27, 60, 3],
          ![63, -14, 56, 7], ![37, -63, 40, 1], ![16, -16, 64, 4], ![14, -26, 62, 1],
          ![11, -14, 66, 1], ![66, -22, 44, 22], ![47, -51, 48, 1], ![50, -45, 51, 1],
          ![26, -50, 50, 1], ![29, -45, 53, 1], ![54, 0, 0, 54], ![32, -37, 57, 1],
          ![26, -47, 52, 1], ![32, -58, 44, 2], ![40, -44, 53, 1], ![25, -40, 56, 1],
          ![26, -40, 56, 1], ![27, -36, 57, 3], ![38, -58, 44, 2], ![27, -36, 58, 1],
          ![21, -32, 60, 1], ![32, -32, 56, 8], ![37, -45, 53, 1], ![14, -25, 63, 1],
          ![30, -36, 58, 1], ![21, -30, 61, 1], ![32, -50, 50, 2], ![27, -32, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -6, 66, 3], ![24, -40, 56, 2], ![25, -30, 61, 1], ![26, -39, 57, 1],
          ![22, -43, 55, 1], ![41, -39, 56, 1], ![56, -40, 52, 4], ![30, -30, 60, 3],
          ![30, -41, 56, 1], ![18, -22, 64, 2], ![31, -39, 57, 1], ![28, -35, 56, 7],
          ![32, -43, 55, 1], ![22, -26, 63, 1], ![34, -40, 56, 2], ![41, -30, 60, 1],
          ![34, -39, 57, 1], ![28, -48, 52, 2], ![39, -48, 51, 3], ![20, -34, 60, 1],
          ![14, -27, 63, 1], ![25, -44, 55, 1], ![38, -54, 48, 2], ![25, -34, 60, 1],
          ![30, -31, 61, 1], ![48, -60, 36, 12], ![47, -47, 52, 1], ![39, -26, 62, 1],
          ![30, -51, 51, 1], ![29, -29, 62, 1], ![14, -24, 64, 2], ![20, -39, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -50, 50, 1], ![24, -42, 56, 2], ![21, -35, 60, 1], ![22, -11, 68, 1],
          ![33, -12, 66, 3], ![25, -35, 60, 1], ![64, -60, 40, 4], ![30, -39, 58, 1],
          ![52, -61, 43, 1], ![44, -44, 54, 2], ![26, -22, 65, 1], ![12, -18, 66, 3],
          ![34, -59, 46, 1], ![40, -44, 55, 1], ![40, -58, 46, 2], ![22, -40, 58, 1],
          ![24, -40, 58, 1], ![32, -34, 60, 2], ![26, -42, 57, 1], ![24, -44, 56, 1],
          ![26, -44, 56, 1], ![20, -24, 65, 1], ![30, -30, 60, 6], ![38, -41, 57, 1],
          ![21, -32, 62, 1], ![36, -48, 52, 4], ![39, -41, 57, 1], ![36, -35, 60, 1],
          ![14, -19, 67, 1], ![33, -51, 51, 3], ![32, -30, 62, 2], ![22, -41, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -37, 60, 1], ![24, -36, 60, 2], ![21, -35, 61, 1], ![26, -37, 60, 1],
          ![10, -9, 70, 1], ![25, -35, 61, 1], ![56, 0, 0, 56], ![31, -32, 62, 1],
          ![48, -30, 60, 3], ![24, -32, 62, 2], ![55, -66, 33, 11], ![44, -57, 48, 1],
          ![22, -31, 63, 1], ![37, -50, 53, 1], ![20, -22, 66, 2], ![54, -36, 54, 9],
          ![24, -42, 58, 1], ![18, -28, 64, 2], ![24, -44, 57, 1], ![19, -34, 62, 1],
          ![21, -34, 62, 1], ![69, -23, 46, 23], ![42, -54, 50, 2], ![102, -34, 34, 17],
          ![32, -51, 53, 1], ![36, -56, 48, 4], ![18, -30, 63, 3], ![32, -46, 56, 1],
          ![34, -42, 58, 1], ![39, -57, 49, 1], ![20, -38, 60, 2], ![16, -25, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -46, 56, 1], ![66, -12, 60, 6], ![41, -54, 51, 1], ![32, -63, 45, 1],
          ![26, 39, 65, 13], ![22, -22, 67, 1], ![44, -56, 48, 4], ![37, -38, 60, 1],
          ![39, -42, 58, 1], ![80, -40, 50, 2], ![25, -25, 66, 1], ![15, -26, 66, 1],
          ![42, -27, 63, 3], ![42, -70, 35, 7], ![34, -64, 44, 2], ![46, -47, 55, 1],
          ![25, -40, 60, 1], ![44, -52, 52, 2], ![31, -57, 50, 1], ![57, 0, 0, 57],
          ![34, -54, 52, 1], ![16, -24, 67, 1], ![48, -48, 54, 2], ![31, -40, 60, 1],
          ![28, -36, 62, 1], ![80, -40, 48, 8], ![21, -24, 67, 1], ![39, -54, 52, 1],
          ![39, -60, 48, 1], ![34, -46, 57, 1], ![60, -24, 60, 6], ![35, -40, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -39, 61, 1], ![72, -64, 40, 2], ![49, -34, 61, 1], ![19, -22, 68, 1],
          ![22, -35, 63, 1], ![21, -33, 63, 3], ![44, -68, 40, 4], ![52, -47, 55, 1],
          ![6, -9, 72, 1], ![54, -34, 60, 2], ![31, -47, 57, 1], ![26, -49, 56, 1],
          ![34, -45, 58, 1], ![14, -26, 67, 1], ![26, -32, 64, 2], ![22, -42, 60, 1],
          ![0, 9, 72, 9], ![28, -32, 64, 2], ![20, -36, 63, 1], ![36, -39, 61, 1],
          ![25, -46, 58, 1], ![25, -36, 63, 1], ![28, -52, 54, 2], ![18, -27, 66, 3],
          ![32, -42, 60, 1], ![48, -24, 64, 4], ![17, -32, 65, 1], ![20, -24, 68, 1],
          ![26, -29, 66, 1], ![41, -47, 57, 1], ![40, -58, 50, 2], ![22, -41, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -43, 60, 1], ![58, 0, 0, 58], ![27, -27, 66, 3], ![24, -37, 63, 1],
          ![22, -18, 70, 1], ![63, -51, 52, 1], ![64, -28, 60, 4], ![25, -30, 66, 1],
          ![49, -42, 56, 7], ![24, -24, 66, 6], ![52, -36, 61, 1], ![44, -56, 52, 1],
          ![42, -26, 66, 1], ![31, -49, 57, 1], ![28, -50, 56, 2], ![20, -31, 66, 1],
          ![15, -26, 68, 1], ![10, -12, 72, 2], ![37, -43, 60, 1], ![32, -51, 56, 1],
          ![30, -42, 60, 3], ![41, -52, 55, 1], ![50, -58, 50, 2], ![46, -65, 46, 1],
          ![41, -60, 50, 1], ![40, -40, 60, 4], ![37, -51, 56, 1], ![42, -57, 51, 3],
          ![40, -41, 61, 1], ![34, -62, 49, 1], ![32, -54, 54, 2], ![46, -50, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -51, 56, 1], ![24, -44, 60, 2], ![49, -39, 61, 1], ![26, -45, 60, 1],
          ![28, -41, 62, 1], ![29, -41, 62, 1], ![72, -24, 48, 24], ![44, -49, 57, 1],
          ![53, -56, 52, 1], ![32, -40, 62, 2], ![25, -49, 58, 1], ![26, -35, 65, 1],
          ![30, -49, 58, 1], ![3, 0, 75, 3], ![76, -42, 54, 2], ![14, -14, 70, 7],
          ![59, 0, 0, 59], ![32, -58, 52, 2], ![24, -44, 61, 1], ![27, -42, 62, 1],
          ![41, -30, 66, 1], ![29, -44, 61, 1], ![38, -58, 52, 2], ![38, -41, 62, 1],
          ![45, -42, 60, 3], ![40, 4, 72, 4], ![39, -41, 62, 1], ![55, 0, 66, 11],
          ![28, -31, 67, 1], ![39, -51, 57, 1], ![42, -44, 60, 2], ![66, -48, 54, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -50, 58, 1], ![24, -42, 62, 2], ![19, -27, 69, 1], ![20, -21, 71, 1],
          ![26, -45, 61, 1], ![21, -37, 65, 1], ![24, -36, 64, 4], ![30, -45, 61, 1],
          ![30, -41, 63, 1], ![18, -34, 66, 2], ![33, -45, 60, 3], ![52, -65, 39, 13],
          ![52, -41, 61, 1], ![41, -44, 61, 1], ![32, -38, 64, 2], ![34, -34, 66, 1],
          ![36, -54, 56, 1], ![108, -36, 36, 18], ![32, -32, 67, 1], ![24, -44, 62, 1],
          ![26, -44, 62, 1], ![25, -46, 61, 1], ![24, -24, 70, 2], ![26, -25, 70, 1],
          ![20, -36, 66, 1], ![80, -80, 16, 16], ![25, -31, 68, 1], ![25, -36, 66, 1],
          ![42, -21, 69, 3], ![21, -34, 67, 1], ![50, -52, 56, 2], ![40, -51, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -47, 60, 1], ![40, -60, 52, 2], ![26, -34, 67, 1], ![42, -51, 57, 3],
          ![16, -27, 70, 1], ![45, -59, 53, 1], ![28, -28, 68, 4], ![34, -52, 58, 1],
          ![32, -57, 55, 1], ![38, -34, 66, 2], ![77, -63, 42, 7], ![36, -57, 55, 1],
          ![61, -42, 60, 1], ![34, -54, 57, 1], ![36, -30, 66, 6], ![39, -52, 58, 1],
          ![20, -5, 76, 1], ![18, -4, 76, 2], ![34, -34, 67, 1], ![32, -56, 56, 1],
          ![21, -22, 72, 1], ![27, -42, 63, 3], ![34, -64, 50, 2], ![37, -62, 52, 1],
          ![28, -46, 62, 1], ![52, -64, 48, 4], ![45, -46, 61, 1], ![44, -52, 58, 1],
          ![41, -62, 52, 1], ![24, -36, 67, 1], ![52, -60, 52, 2], ![30, -50, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -21, 72, 3], ![20, -22, 72, 2], ![28, -36, 67, 1], ![56, -30, 66, 1],
          ![25, -34, 68, 1], ![25, -26, 71, 1], ![24, -40, 64, 4], ![33, -36, 66, 3],
          ![45, -56, 56, 1], ![64, -72, 42, 2], ![24, -32, 69, 1], ![22, -37, 67, 1],
          ![26, -49, 61, 1], ![29, -49, 61, 1], ![48, -72, 44, 2], ![21, -30, 70, 1],
          ![61, 0, 0, 61], ![28, 42, 70, 14], ![36, -36, 63, 9], ![51, -62, 52, 1],
          ![36, -47, 62, 1], ![27, -35, 68, 1], ![30, -22, 72, 2], ![34, -39, 66, 1],
          ![21, -40, 66, 1], ![60, -72, 36, 12], ![27, -21, 73, 1], ![29, -24, 72, 1],
          ![44, -77, 33, 11], ![45, -44, 63, 1], ![20, -30, 70, 2], ![22, -36, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -30, 70, 1], ![64, -52, 56, 2], ![54, -54, 57, 1], ![16, -29, 71, 1],
          ![78, -60, 48, 3], ![44, -56, 57, 1], ![72, -16, 64, 8], ![32, -57, 57, 1],
          ![22, -43, 65, 1], ![24, -40, 66, 2], ![25, -41, 66, 1], ![30, -45, 63, 3],
          ![24, -39, 67, 1], ![17, -27, 72, 1], ![32, -44, 64, 2], ![30, -41, 66, 1],
          ![24, -37, 68, 1], ![34, -44, 64, 2], ![27, -51, 61, 1], ![30, -51, 61, 1],
          ![34, -49, 62, 1], ![41, -42, 65, 1], ![30, -36, 66, 6], ![36, -49, 62, 1],
          ![37, -56, 58, 1], ![20, -24, 72, 4], ![25, -44, 65, 1], ![19, -22, 74, 1],
          ![45, -34, 68, 1], ![42, -30, 69, 3], ![32, -18, 74, 2], ![36, -39, 67, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -37, 68, 1], ![62, 0, 0, 62], ![41, -49, 62, 1], ![40, -36, 68, 1],
          ![42, -68, 50, 1], ![17, -26, 73, 1], ![28, -24, 72, 4], ![35, -60, 56, 1],
          ![51, -60, 54, 3], ![18, -22, 74, 2], ![22, -26, 73, 1], ![37, -32, 70, 1],
          ![70, -70, 42, 7], ![49, -59, 56, 1], ![22, -28, 72, 2], ![36, -33, 69, 3],
          ![28, -41, 67, 1], ![68, -72, 44, 2], ![19, -37, 69, 1], ![36, -59, 57, 1],
          ![28, -51, 62, 1], ![47, -51, 61, 1], ![34, -42, 66, 2], ![20, -35, 70, 1],
          ![40, -54, 60, 1], ![32, -40, 64, 8], ![33, -15, 75, 3], ![32, -61, 56, 1],
          ![26, -35, 70, 1], ![22, -42, 67, 1], ![32, -54, 60, 2], ![22, -40, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 68, 1], ![24, -24, 72, 6], ![45, -44, 65, 1], ![38, -41, 67, 1],
          ![34, -37, 69, 1], ![19, -31, 72, 1], ![36, -36, 68, 4], ![27, -52, 62, 1],
          ![52, -51, 61, 1], ![22, -30, 72, 2], ![49, -65, 53, 1], ![36, -44, 66, 1],
          ![36, -63, 54, 3], ![29, -54, 61, 1], ![48, -60, 56, 2], ![26, -45, 66, 1],
          ![22, -41, 68, 1], ![28, -48, 64, 2], ![26, -34, 71, 1], ![63, 0, 0, 63],
          ![114, -38, 38, 19], ![25, -29, 73, 1], ![30, -30, 72, 2], ![22, -37, 70, 1],
          ![41, -52, 62, 1], ![48, -52, 60, 4], ![35, -45, 66, 1], ![36, -47, 65, 1],
          ![20, -35, 71, 1], ![37, -47, 65, 1], ![36, -24, 72, 6], ![38, -61, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -21, 76, 1], ![54, -60, 56, 2], ![31, -55, 61, 1], ![16, -25, 75, 1],
          ![30, -46, 66, 1], ![51, -63, 54, 3], ![44, -80, 40, 4], ![22, -38, 70, 1],
          ![55, -54, 60, 1], ![34, -36, 70, 2], ![29, -52, 63, 1], ![27, -38, 70, 1],
          ![39, -60, 58, 1], ![46, -42, 67, 1], ![44, -62, 56, 2], ![29, -54, 62, 1],
          ![48, -42, 66, 3], ![30, -32, 72, 2], ![85, -85, 17, 17], ![32, -38, 70, 1],
          ![24, -15, 78, 1], ![25, -49, 65, 1], ![78, -26, 52, 26], ![51, -54, 60, 3],
          ![40, -65, 55, 1], ![68, -48, 60, 4], ![32, -36, 71, 1], ![46, -55, 61, 1],
          ![29, -34, 72, 1], ![35, -49, 65, 1], ![24, -22, 76, 2], ![30, -39, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -34, 72, 1], ![48, -28, 72, 2], ![15, -15, 78, 3], ![41, -64, 56, 1],
          ![50, -51, 63, 1], ![29, -32, 73, 1], ![64, 0, 0, 64], ![40, -49, 65, 1],
          ![21, -40, 70, 1], ![30, -54, 60, 6], ![30, -50, 65, 1], ![52, -60, 58, 1],
          ![52, -51, 63, 1], ![55, -55, 55, 11], ![56, -70, 42, 14], ![30, -40, 70, 1],
          ![54, -69, 52, 1], ![38, -64, 56, 2], ![30, -54, 63, 1], ![24, -36, 72, 1],
          ![90, -45, 54, 9], ![38, -46, 67, 1], ![62, -70, 50, 2], ![26, -47, 67, 1],
          ![29, -56, 62, 1], ![56, -36, 68, 4], ![29, -49, 66, 1], ![57, -42, 66, 3],
          ![32, -47, 67, 1], ![70, -50, 61, 1], ![28, -52, 64, 2], ![26, -39, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -45, 68, 1], ![48, -64, 56, 2], ![52, -56, 61, 1], ![24, -32, 74, 1],
          ![34, -36, 72, 1], ![45, -59, 60, 1], ![60, 0, 72, 12], ![32, -55, 63, 1],
          ![22, -35, 73, 1], ![40, -48, 66, 2], ![21, -30, 75, 1], ![36, -60, 60, 1],
          ![26, -50, 66, 1], ![30, -42, 69, 3], ![52, -30, 72, 2], ![38, -36, 72, 1],
          ![40, -60, 60, 1], ![52, -70, 52, 2], ![32, -52, 65, 1], ![35, -50, 66, 1],
          ![39, -24, 76, 1], ![35, -35, 70, 7], ![26, -32, 74, 2], ![37, -46, 68, 1],
          ![27, -36, 72, 3], ![48, -80, 40, 8], ![25, -36, 73, 1], ![24, -47, 68, 1],
          ![22, -43, 70, 1], ![29, -47, 68, 1], ![28, -50, 66, 2], ![42, -48, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -29, 76, 1], ![40, -60, 60, 2], ![21, -39, 72, 1], ![24, -39, 72, 1],
          ![32, -43, 70, 1], ![17, -32, 75, 1], ![20, -36, 72, 4], ![50, -60, 60, 1],
          ![32, -41, 71, 1], ![34, -54, 64, 2], ![18, -30, 75, 3], ![16, -27, 77, 1],
          ![42, -42, 70, 1], ![39, -47, 68, 1], ![32, -38, 72, 2], ![40, -51, 66, 1],
          ![20, -30, 76, 1], ![60, -54, 60, 6], ![40, -60, 61, 1], ![40, -69, 55, 1],
          ![42, -51, 66, 1], ![65, -30, 71, 1], ![42, -54, 64, 2], ![37, -62, 60, 1],
          ![60, -74, 50, 1], ![88, -60, 52, 4], ![19, -25, 78, 1], ![40, -41, 71, 1],
          ![45, -60, 60, 3], ![17, -31, 76, 1], ![32, -34, 74, 2], ![30, -30, 76, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -47, 69, 1], ![56, -52, 64, 2], ![29, -47, 69, 1], ![48, -60, 60, 3],
          ![28, -51, 67, 1], ![31, -45, 70, 1], ![16, -28, 76, 4], ![16, -29, 77, 1],
          ![20, -39, 73, 1], ![34, -52, 66, 2], ![25, -39, 73, 1], ![32, -63, 60, 1],
          ![46, -59, 62, 1], ![19, -37, 74, 1], ![66, 0, 0, 66], ![24, -37, 74, 1],
          ![77, -14, 70, 7], ![68, -64, 56, 2], ![39, -47, 69, 1], ![40, -49, 68, 1],
          ![20, -35, 75, 1], ![81, -27, 54, 27], ![44, -76, 50, 2], ![26, -42, 72, 1],
          ![27, -42, 72, 1], ![52, -44, 68, 4], ![24, -40, 73, 1], ![38, -41, 72, 1],
          ![29, -54, 66, 1], ![65, -78, 39, 13], ![20, -32, 76, 2], ![34, -54, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block055Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -57, 63, 3], ![24, -32, 76, 2], ![36, -44, 71, 1], ![39, -50, 68, 1],
          ![34, -61, 62, 1], ![19, -31, 77, 1], ![56, -48, 64, 8], ![48, -51, 66, 3],
          ![40, -39, 73, 1], ![42, -60, 62, 2], ![60, -56, 63, 1], ![32, -51, 68, 1],
          ![21, -34, 76, 1], ![27, -41, 73, 1], ![28, -54, 66, 2], ![57, -42, 70, 1],
          ![44, -50, 68, 1], ![32, -10, 82, 2], ![51, -51, 66, 3], ![36, -45, 71, 1],
          ![32, -41, 73, 1], ![21, -32, 77, 1], ![38, -54, 66, 2], ![70, -28, 70, 7],
          ![26, -37, 75, 1], ![48, -84, 36, 12], ![35, -41, 73, 1], ![20, -35, 76, 1],
          ![40, -55, 66, 1], ![49, -61, 62, 1], ![44, -64, 60, 2], ![31, -44, 72, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block055_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 55
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block056Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -35, 76, 1], ![40, -42, 72, 2], ![41, -57, 65, 1], ![67, 0, 0, 67],
          ![45, -72, 54, 3], ![22, -38, 75, 1], ![44, -56, 64, 4], ![40, -41, 73, 1],
          ![36, -44, 72, 1], ![38, -38, 74, 2], ![41, -64, 61, 1], ![81, -54, 60, 3],
          ![22, -36, 76, 1], ![52, -72, 55, 1], ![48, -54, 66, 2], ![39, -44, 72, 1],
          ![40, -56, 66, 1], ![40, -62, 62, 2], ![35, -35, 76, 1], ![32, -30, 78, 1],
          ![42, -56, 66, 1], ![37, -32, 77, 1], ![90, -90, 18, 18], ![50, -55, 66, 1],
          ![51, -62, 62, 1], ![16, -16, 80, 8], ![49, -64, 61, 1], ![45, -56, 66, 1],
          ![19, -32, 78, 1], ![36, -36, 75, 3], ![20, 2, 86, 2], ![26, -50, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block056_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 56
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block057Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -46, 72, 1], ![52, -58, 64, 2], ![29, -52, 69, 1], ![24, -42, 74, 1],
          ![52, -47, 70, 1], ![49, -54, 67, 1], ![60, -36, 72, 4], ![29, -42, 74, 1],
          ![60, -72, 54, 3], ![12, -20, 82, 2], ![29, -56, 67, 1], ![59, -54, 66, 1],
          ![37, -70, 58, 1], ![42, -38, 75, 1], ![24, -26, 80, 2], ![30, -30, 78, 3],
          ![40, -50, 70, 1], ![44, -72, 56, 2], ![28, -28, 77, 7], ![46, -67, 60, 1],
          ![34, -32, 78, 1], ![29, -45, 73, 1], ![26, -42, 74, 2], ![42, -36, 76, 1],
          ![34, -49, 71, 1], ![68, 0, 0, 68], ![21, -39, 75, 3], ![32, -55, 68, 1],
          ![34, -45, 73, 1], ![21, -39, 76, 1], ![20, -38, 76, 2], ![25, -34, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block057_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 57
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block058Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -57, 67, 1], ![36, -54, 66, 6], ![37, -45, 73, 1], ![36, -57, 67, 1],
          ![22, -37, 77, 1], ![26, -50, 71, 1], ![40, -44, 72, 4], ![27, -52, 70, 1],
          ![60, -39, 73, 1], ![38, -42, 74, 2], ![22, -42, 75, 1], ![42, -47, 72, 1],
          ![42, -57, 66, 3], ![37, -27, 80, 1], ![24, -22, 82, 2], ![30, -56, 68, 1],
          ![32, -56, 68, 1], ![52, -78, 52, 2], ![57, -46, 71, 1], ![12, -15, 84, 3],
          ![50, -71, 58, 1], ![79, -59, 61, 1], ![38, -62, 64, 2], ![31, -40, 76, 1],
          ![24, -47, 73, 1], ![84, -28, 56, 28], ![29, -47, 73, 1], ![20, -36, 78, 1],
          ![22, -43, 75, 1], ![37, -42, 75, 1], ![24, -30, 78, 6], ![66, -44, 66, 11]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block058_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 58
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block059Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -41, 76, 1], ![24, -40, 76, 2], ![49, -34, 77, 1], ![40, -60, 66, 1],
          ![32, -43, 75, 1], ![45, -63, 63, 3], ![88, -72, 48, 8], ![14, -26, 82, 1],
          ![26, -39, 77, 1], ![18, -18, 84, 2], ![39, -47, 73, 1], ![44, -65, 63, 1],
          ![34, -59, 67, 1], ![42, -62, 65, 1], ![34, -40, 76, 2], ![22, -32, 80, 1],
          ![69, 0, 0, 69], ![60, -32, 76, 2], ![11, -17, 85, 1], ![46, -39, 76, 1],
          ![26, -32, 80, 1], ![37, -61, 66, 1], ![42, -44, 74, 2], ![81, -18, 72, 9],
          ![44, -47, 73, 1], ![80, -60, 60, 4], ![37, -66, 63, 1], ![32, -63, 65, 1],
          ![42, -61, 66, 1], ![37, -63, 65, 1], ![28, -18, 84, 2], ![24, -47, 74, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block059_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 59
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block060Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -51, 72, 1], ![32, -50, 72, 2], ![51, -39, 75, 3], ![42, -63, 65, 1],
          ![46, -69, 61, 1], ![65, -41, 73, 1], ![36, -48, 72, 4], ![34, -47, 74, 1],
          ![20, -31, 81, 1], ![42, -30, 78, 6], ![29, -57, 69, 1], ![38, -51, 72, 1],
          ![34, -57, 69, 1], ![29, -41, 77, 1], ![40, -50, 72, 2], ![50, -61, 66, 1],
          ![30, -59, 68, 1], ![52, -48, 72, 2], ![35, -59, 68, 1], ![44, -39, 77, 1],
          ![126, -42, 42, 21], ![21, -29, 82, 1], ![18, -28, 82, 2], ![26, -44, 76, 1],
          ![34, -61, 67, 1], ![32, 48, 80, 16], ![22, -42, 77, 1], ![12, -21, 84, 3],
          ![31, -44, 76, 1], ![37, -50, 73, 1], ![40, -42, 76, 2], ![22, -40, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block060_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 60
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block061Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 78, 1], ![24, -34, 80, 2], ![45, -59, 68, 1], ![50, -41, 76, 1],
          ![44, -69, 62, 1], ![41, -54, 71, 1], ![60, -60, 60, 12], ![26, -47, 75, 1],
          ![65, 0, 78, 13], ![32, -48, 74, 2], ![35, -65, 65, 1], ![46, -45, 75, 1],
          ![30, -55, 71, 1], ![33, -45, 75, 3], ![32, -34, 80, 2], ![34, -29, 82, 1],
          ![50, -59, 68, 1], ![52, -54, 70, 2], ![25, -41, 78, 1], ![56, -40, 76, 1],
          ![36, -57, 70, 1], ![37, -57, 70, 1], ![22, -30, 82, 2], ![30, -41, 78, 1],
          ![36, -45, 72, 9], ![48, -64, 64, 4], ![53, -51, 72, 1], ![42, -35, 77, 7],
          ![25, -46, 76, 1], ![37, -26, 83, 1], ![44, -52, 72, 2], ![90, -60, 60, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block061_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 61
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block062Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 11, 88, 11], ![24, -36, 80, 2], ![32, -56, 71, 1], ![24, -42, 78, 1],
          ![42, -40, 78, 1], ![37, -41, 78, 1], ![56, -48, 72, 4], ![29, -42, 78, 1],
          ![39, -54, 72, 1], ![84, -52, 66, 2], ![39, -63, 66, 3], ![26, -35, 81, 1],
          ![41, -54, 72, 1], ![36, -44, 77, 1], ![32, -24, 84, 2], ![22, -38, 80, 1],
          ![30, -49, 75, 1], ![60, -84, 48, 6], ![59, -57, 69, 1], ![27, -38, 80, 1],
          ![34, -62, 68, 1], ![49, -79, 56, 1], ![24, -32, 82, 2], ![42, -46, 76, 1],
          ![39, -62, 68, 1], ![20, -24, 84, 4], ![25, -36, 81, 1], ![32, -38, 80, 1],
          ![60, -33, 78, 3], ![36, -64, 67, 1], ![52, -70, 62, 2], ![54, -41, 77, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block062_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 62
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 063 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block063Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![71, 0, 0, 71], ![20, -38, 80, 2], ![87, -29, 58, 29], ![42, -21, 84, 3],
          ![40, -59, 70, 1], ![95, -95, 19, 19], ![80, -80, 48, 8], ![34, -52, 74, 1],
          ![29, -56, 72, 1], ![30, -38, 80, 2], ![55, -51, 73, 1], ![44, -42, 78, 1],
          ![30, -44, 78, 1], ![34, -46, 77, 1], ![72, -42, 72, 6], ![38, -56, 72, 1],
          ![41, -32, 82, 1], ![44, -36, 80, 2], ![35, -39, 80, 1], ![25, -40, 80, 1],
          ![35, -60, 70, 1], ![36, -60, 69, 3], ![70, -84, 42, 14], ![42, -38, 80, 1],
          ![26, -47, 77, 1], ![16, 20, 92, 4], ![29, -55, 73, 1], ![32, -55, 73, 1],
          ![50, -59, 70, 1], ![29, -45, 78, 1], ![60, -52, 72, 2], ![49, -42, 78, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block063_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 63
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block063Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 064 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block064Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -27, 84, 3], ![40, -38, 80, 2], ![57, -56, 71, 1], ![36, -47, 77, 1],
          ![34, -59, 71, 1], ![37, -47, 77, 1], ![40, -36, 80, 4], ![42, -42, 78, 3],
          ![28, -36, 82, 1], ![18, -24, 86, 2], ![21, -39, 81, 1], ![24, -39, 81, 1],
          ![30, -50, 76, 1], ![32, -52, 75, 1], ![32, -40, 80, 2], ![64, -77, 58, 1],
          ![40, -40, 80, 1], ![64, -42, 76, 2], ![36, -36, 81, 3], ![32, -46, 78, 1],
          ![34, -36, 82, 1], ![37, -56, 73, 1], ![62, -74, 60, 2], ![26, -42, 80, 1],
          ![27, -42, 80, 1], ![72, 0, 0, 72], ![40, -56, 73, 1], ![40, -50, 76, 1],
          ![37, -46, 78, 1], ![35, -42, 77, 7], ![28, -50, 76, 2], ![26, -49, 77, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block064_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 64
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block064Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 065 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block065Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -51, 76, 1], ![32, -54, 74, 2], ![31, -49, 77, 1], ![40, -46, 78, 1],
          ![30, -45, 78, 3], ![29, -57, 73, 1], ![36, -48, 76, 4], ![34, -57, 73, 1],
          ![22, -43, 80, 1], ![38, -50, 76, 2], ![31, -59, 72, 1], ![48, -90, 48, 3],
          ![46, -50, 76, 1], ![39, -57, 73, 1], ![26, -32, 84, 2], ![52, -91, 39, 13],
          ![32, -61, 71, 1], ![28, -32, 84, 2], ![41, -69, 66, 1], ![42, -51, 76, 1],
          ![30, -41, 81, 1], ![30, -54, 75, 1], ![60, -36, 78, 6], ![32, -63, 70, 1],
          ![44, -39, 81, 1], ![44, -8, 88, 4], ![37, -43, 80, 1], ![25, -44, 80, 1],
          ![44, -49, 77, 1], ![48, -72, 63, 3], ![44, -22, 86, 2], ![30, -44, 80, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block065_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 65
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block065Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 066 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block066Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![47, -66, 68, 1], ![32, -38, 82, 2], ![37, -41, 81, 1], ![56, -49, 76, 1],
          ![34, -39, 82, 1], ![49, -57, 73, 1], ![40, -40, 80, 4], ![35, -44, 80, 1],
          ![57, -42, 78, 3], ![22, -34, 84, 2], ![45, -81, 58, 1], ![49, -36, 82, 1],
          ![16, -27, 87, 1], ![29, -57, 74, 1], ![24, -44, 80, 2], ![48, -45, 78, 3],
          ![56, -62, 70, 1], ![132, -44, 44, 22], ![31, -29, 86, 1], ![73, 0, 0, 73],
          ![25, -30, 86, 1], ![39, -57, 74, 1], ![54, -54, 74, 2], ![52, -63, 70, 1],
          ![28, -28, 84, 7], ![52, -64, 68, 4], ![54, -90, 45, 9], ![38, -61, 72, 1],
          ![28, -41, 82, 1], ![29, -41, 82, 1], ![42, -60, 72, 2], ![20, -39, 83, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block066_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 66
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block066Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 067 of representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block067Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -50, 78, 1], ![72, -72, 60, 6], ![55, -51, 76, 1], ![36, -54, 76, 1],
          ![46, -55, 75, 1], ![24, -44, 81, 1], ![64, -80, 48, 16], ![37, -50, 78, 1],
          ![39, -54, 76, 1], ![42, -64, 70, 2], ![61, -52, 75, 1], ![39, -50, 78, 1],
          ![63, -42, 78, 3], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block067_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code 67
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block067Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Witnesses :
    Fin 68 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block007Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block016Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block024Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block033Witnesses])))
    (Fin.append
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block041Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block050Witnesses]))
      (Fin.append
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block054Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block055Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block056Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block057Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block058Witnesses])
        (![oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block059Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block060Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block061Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block062Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block063Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block064Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block065Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block066Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block067Witnesses])))

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152_checked :
    ∀ b : Fin 68,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block054_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block055_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block056_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block057_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block058_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block059_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block060_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block061_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block062_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block063_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block064_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block065_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block066_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Block067_checked

/-- The checked finite certificate for representative 152. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative152_checked

end Freely290
