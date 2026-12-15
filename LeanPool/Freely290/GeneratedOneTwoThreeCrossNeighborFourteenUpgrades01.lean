/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationCore

/-! # Generated one two three cross neighbor fourteen upgrades 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 3, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 1, 1, 1], ![2, 2, 2, 2], ![2, 0, 3, 1], ![3, 3, 3, 3], ![5, -5, 0, 1],
          ![8, -5, 0, 1], ![4, 4, 4, 4], ![5, -1, 5, 1], ![1, 1, 6, 1], ![4, 0, 6, 2],
          ![6, 1, 6, 1], ![6, -2, 6, 1], ![5, -5, 5, 1], ![8, -5, 5, 1], ![6, 6, 6, 6],
          ![5, -3, 7, 1], ![11, -2, 6, 1], ![10, -10, 0, 2], ![10, -2, 7, 1],
          ![7, 7, 7, 7], ![7, -3, 8, 1], ![6, 0, 9, 3], ![16, -10, 0, 2], ![5, -7, 7, 1],
          ![3, 0, 10, 1], ![8, 8, 8, 8], ![6, -8, 7, 1], ![6, -2, 10, 1], ![1, 1, 11, 1],
          ![10, -11, 5, 1], ![10, -2, 10, 2], ![9, -8, 8, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 9, 9, 9], ![2, 2, 12, 2], ![10, -7, 9, 1], ![6, 2, 12, 1], ![9, -6, 10, 1],
          ![6, -7, 10, 1], ![8, 0, 12, 4], ![15, -15, 0, 3], ![11, -7, 10, 1],
          ![12, 2, 12, 2], ![4, -1, 13, 1], ![15, -6, 10, 1], ![7, -5, 12, 1],
          ![4, -3, 13, 1], ![12, -4, 12, 2], ![8, -10, 10, 1], ![11, 11, 11, 11],
          ![10, -10, 10, 2], ![24, -15, 0, 3], ![9, -11, 10, 1], ![6, -8, 12, 1],
          ![14, -1, 13, 1], ![16, -10, 10, 2], ![9, -12, 10, 1], ![11, -12, 10, 1],
          ![12, 12, 12, 12], ![6, -2, 15, 1], ![7, -10, 12, 1], ![1, 1, 16, 1],
          ![9, -12, 11, 1], ![10, -6, 14, 2], ![7, -11, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -5, 15, 1], ![22, -4, 12, 2], ![7, -10, 13, 1], ![13, 13, 13, 13],
          ![15, -3, 15, 3], ![10, -6, 15, 1], ![20, -20, 0, 4], ![9, -7, 15, 1],
          ![15, -12, 12, 1], ![20, -4, 14, 2], ![14, -11, 13, 1], ![3, 3, 18, 3],
          ![15, -13, 12, 1], ![16, -13, 12, 1], ![14, 14, 14, 14], ![9, -13, 13, 1],
          ![11, -17, 10, 1], ![14, -6, 16, 2], ![10, -10, 15, 1], ![9, -1, 18, 1],
          ![11, -5, 17, 1], ![6, -9, 16, 1], ![12, 0, 18, 6], ![11, -9, 16, 1],
          ![12, -16, 12, 1], ![32, -20, 0, 4], ![6, -8, 17, 1], ![0, 4, 20, 1],
          ![5, -6, 18, 1], ![18, 3, 18, 3], ![10, -14, 14, 2], ![15, -17, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 20, 1], ![6, 0, 20, 2], ![7, -10, 17, 1], ![7, -8, 18, 1], ![9, -8, 18, 1],
          ![20, -17, 12, 1], ![16, 16, 16, 16], ![9, -13, 16, 1], ![18, -6, 18, 3],
          ![12, -16, 14, 2], ![14, -13, 16, 1], ![7, -10, 18, 1], ![5, -5, 20, 1],
          ![8, -5, 20, 1], ![12, -4, 20, 2], ![15, -15, 15, 3], ![9, -11, 18, 1],
          ![2, 2, 22, 2], ![25, -16, 13, 1], ![17, 17, 17, 17], ![9, -7, 20, 1],
          ![14, 0, 21, 7], ![20, -22, 10, 2], ![21, -20, 12, 1], ![12, -16, 16, 1],
          ![20, -4, 20, 4], ![24, -15, 15, 3], ![11, -15, 17, 1], ![17, -16, 16, 1],
          ![6, -7, 21, 1], ![18, -16, 16, 2], ![8, -10, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 20, 1], ![18, 18, 18, 18], ![9, -8, 21, 1], ![19, -13, 18, 1],
          ![9, -11, 20, 1], ![6, -9, 21, 1], ![4, 4, 24, 4], ![11, -9, 21, 1],
          ![5, -7, 22, 1], ![20, -14, 18, 2], ![10, -7, 22, 1], ![31, -22, 10, 1],
          ![15, -9, 21, 3], ![11, -18, 17, 1], ![12, 4, 24, 2], ![19, -11, 20, 1],
          ![19, 19, 19, 19], ![18, -12, 20, 2], ![10, -6, 23, 1], ![33, -6, 18, 3],
          ![35, -11, 15, 1], ![16, -25, 12, 1], ![12, -14, 20, 2], ![12, -18, 18, 1],
          ![14, -18, 18, 1], ![16, 0, 24, 8], ![12, -13, 21, 1], ![24, -16, 18, 1],
          ![15, -15, 20, 1], ![17, -20, 17, 1], ![30, -30, 0, 6], ![10, -16, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -22, 16, 1], ![22, -14, 20, 2], ![11, -10, 23, 1], ![15, -12, 22, 1],
          ![5, -5, 25, 1], ![30, -6, 21, 3], ![24, 4, 24, 4], ![17, -20, 18, 1],
          ![15, -13, 22, 1], ![8, -2, 26, 2], ![15, -22, 17, 1], ![20, -12, 22, 1],
          ![19, -17, 20, 1], ![24, -13, 21, 1], ![30, -12, 20, 2], ![21, -17, 20, 1],
          ![21, 21, 21, 21], ![14, -10, 24, 2], ![14, -17, 21, 1], ![7, -1, 27, 1],
          ![21, -24, 16, 1], ![20, -23, 17, 1], ![8, -6, 26, 2], ![21, -9, 24, 3],
          ![27, -20, 18, 1], ![24, -8, 24, 4], ![10, -10, 25, 1], ![15, -20, 20, 1],
          ![11, -15, 23, 1], ![19, -18, 21, 1], ![16, -20, 20, 2], ![5, -1, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -8, 26, 1], ![22, 22, 22, 22], ![18, 0, 27, 9], ![11, -18, 22, 1],
          ![22, 4, 26, 1], ![24, -23, 18, 1], ![20, -20, 20, 4], ![21, -15, 23, 1],
          ![19, -7, 26, 1], ![48, -30, 0, 6], ![6, -8, 27, 1], ![7, -11, 26, 1],
          ![21, -18, 22, 1], ![12, -21, 21, 1], ![18, -22, 20, 2], ![17, -21, 21, 1],
          ![21, -25, 18, 1], ![12, -16, 24, 2], ![21, -12, 25, 1], ![23, 23, 23, 23],
          ![15, -21, 21, 3], ![10, -17, 24, 1], ![28, -2, 26, 2], ![35, -35, 0, 7],
          ![15, -15, 25, 1], ![32, -20, 20, 4], ![22, -18, 23, 1], ![9, 0, 30, 3],
          ![24, -26, 18, 1], ![14, -16, 25, 1], ![18, -24, 20, 2], ![21, -12, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -23, 21, 1], ![22, -24, 20, 2], ![2, 2, 31, 1], ![11, -10, 28, 1],
          ![12, -10, 28, 1], ![16, -17, 25, 1], ![24, 24, 24, 24], ![9, -11, 28, 1],
          ![15, -13, 27, 1], ![12, -4, 30, 2], ![16, -23, 22, 1], ![15, -26, 20, 1],
          ![15, -11, 28, 1], ![18, -24, 21, 3], ![14, -20, 24, 2], ![17, -31, 16, 1],
          ![11, -17, 26, 1], ![2, 2, 32, 2], ![24, -17, 25, 1], ![11, -7, 30, 1],
          ![25, -26, 20, 1], ![14, -13, 28, 1], ![18, -24, 22, 2], ![12, -18, 26, 1],
          ![18, -6, 30, 3], ![20, -12, 28, 4], ![16, -7, 30, 1], ![15, -22, 24, 1],
          ![19, -13, 28, 1], ![30, -16, 25, 1], ![14, -22, 24, 2], ![3, 3, 33, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -17, 27, 1], ![10, -10, 30, 2], ![22, -13, 28, 1], ![21, -27, 21, 1],
          ![19, -21, 25, 1], ![11, -18, 27, 1], ![44, -8, 24, 4], ![14, -16, 28, 1],
          ![15, -16, 28, 1], ![14, -20, 26, 2], ![30, -33, 15, 3], ![11, -12, 30, 1],
          ![9, -1, 33, 1], ![22, -28, 21, 1], ![26, 26, 26, 26], ![5, -7, 32, 1],
          ![17, -21, 26, 1], ![30, -6, 30, 6], ![56, -35, 0, 7], ![30, -22, 24, 1],
          ![12, -18, 28, 1], ![12, -3, 33, 1], ![20, -12, 30, 2], ![16, -22, 26, 1],
          ![20, -28, 22, 1], ![40, -40, 0, 8], ![9, -12, 31, 1], ![15, -8, 32, 1],
          ![27, -24, 24, 3], ![10, -15, 30, 1], ![18, -14, 30, 2], ![26, -28, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -13, 31, 1], ![30, -24, 24, 2], ![22, 0, 33, 11], ![27, 27, 27, 27],
          ![10, -16, 30, 1], ![15, -22, 27, 1], ![40, -8, 28, 4], ![15, -27, 24, 1],
          ![16, -24, 26, 1], ![28, -22, 26, 2], ![14, -8, 33, 1], ![11, -17, 30, 1],
          ![15, -21, 28, 1], ![19, -26, 25, 1], ![6, 6, 36, 6], ![19, -21, 28, 1],
          ![5, -7, 34, 1], ![30, -26, 24, 2], ![10, -7, 34, 1], ![29, -23, 26, 1],
          ![15, -13, 32, 1], ![30, -21, 27, 3], ![32, -26, 24, 2], ![25, -16, 30, 1],
          ![21, -27, 25, 1], ![28, 28, 28, 28], ![22, -30, 23, 1], ![11, -17, 31, 1],
          ![7, -1, 36, 1], ![30, -22, 27, 1], ![18, -26, 26, 2], ![19, -23, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, 6, 36, 3], ![22, -34, 20, 2], ![12, -13, 33, 1], ![15, -20, 30, 1],
          ![11, -7, 35, 1], ![30, -21, 28, 1], ![28, -12, 32, 4], ![27, -18, 30, 3],
          ![20, -20, 30, 1], ![20, -20, 30, 2], ![24, -27, 26, 1], ![15, -21, 30, 1],
          ![10, -12, 34, 1], ![22, -26, 27, 1], ![18, -2, 36, 2], ![17, -25, 28, 1],
          ![29, 29, 29, 29], ![22, -10, 34, 2], ![18, -21, 30, 3], ![11, -18, 32, 1],
          ![16, -22, 30, 1], ![10, -16, 33, 1], ![12, -18, 32, 2], ![9, -11, 35, 1],
          ![15, -26, 28, 1], ![24, 0, 36, 12], ![26, -25, 28, 1], ![20, -32, 24, 1],
          ![21, -18, 32, 1], ![9, -12, 35, 1], ![22, -18, 32, 2], ![24, -26, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -17, 27, 1], ![24, -32, 24, 2], ![24, -31, 25, 1], ![12, -20, 32, 1],
          ![45, -45, 0, 9], ![14, -18, 33, 1], ![64, -40, 0, 8], ![30, -32, 24, 1],
          ![27, -15, 33, 1], ![12, -16, 34, 2], ![19, -18, 33, 1], ![33, -21, 30, 3],
          ![17, -28, 28, 1], ![30, -28, 27, 1], ![0, 8, 40, 2], ![19, -23, 31, 1],
          ![15, -17, 34, 1], ![10, -12, 36, 2], ![26, -22, 31, 1], ![35, -32, 24, 1],
          ![35, -7, 35, 7], ![7, -10, 37, 1], ![36, 6, 36, 6], ![1, 3, 40, 1],
          ![15, -26, 30, 1], ![20, -28, 28, 4], ![14, -16, 35, 1], ![7, -11, 37, 1],
          ![17, -31, 27, 1], ![12, -3, 39, 3], ![30, -34, 24, 2], ![24, -26, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 31, 31, 31], ![6, 0, 40, 2], ![16, -27, 30, 1], ![19, -27, 30, 1],
          ![27, -31, 27, 1], ![26, -20, 33, 1], ![12, 0, 40, 4], ![17, -8, 38, 1],
          ![45, -18, 30, 3], ![14, -20, 34, 2], ![24, -13, 36, 1], ![12, -16, 36, 1],
          ![19, -31, 28, 1], ![22, -26, 31, 1], ![14, -16, 36, 2], ![21, -15, 36, 3],
          ![17, -23, 33, 1], ![18, -16, 36, 2], ![14, -11, 38, 1], ![21, -33, 27, 1],
          ![19, -27, 31, 1], ![26, 0, 39, 13], ![40, -34, 24, 2], ![22, -16, 36, 1],
          ![15, -22, 34, 1], ![32, 32, 32, 32], ![12, -9, 39, 3], ![7, 7, 42, 7],
          ![20, -22, 34, 1], ![17, -28, 31, 1], ![18, -26, 32, 2], ![9, -7, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -18, 36, 1], ![36, -12, 36, 6], ![16, -25, 33, 1], ![29, -23, 33, 1],
          ![15, -27, 32, 1], ![10, -17, 37, 1], ![24, -32, 28, 4], ![15, -17, 37, 1],
          ![25, -11, 38, 1], ![28, -26, 32, 2], ![14, -22, 35, 1], ![27, -36, 26, 1],
          ![24, -30, 30, 3], ![11, -18, 37, 1], ![14, -20, 36, 2], ![27, -25, 33, 1],
          ![20, -28, 32, 1], ![10, -10, 40, 2], ![6, -7, 41, 1], ![33, 33, 33, 33],
          ![16, 2, 42, 1], ![40, -37, 24, 1], ![16, -10, 40, 2], ![26, -28, 32, 1],
          ![19, -32, 30, 1], ![24, -8, 40, 4], ![30, -31, 30, 1], ![24, -32, 30, 1],
          ![9, -12, 40, 1], ![6, -9, 41, 1], ![30, -30, 30, 6], ![14, -12, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -22, 36, 1], ![18, -22, 36, 2], ![17, -8, 41, 1], ![27, -15, 38, 1],
          ![17, -30, 32, 1], ![72, -45, 0, 9], ![4, 4, 44, 4], ![17, -23, 36, 1],
          ![15, -27, 34, 1], ![50, -32, 26, 2], ![20, -27, 34, 1], ![26, -30, 32, 1],
          ![6, -8, 42, 1], ![35, -26, 33, 1], ![34, 34, 34, 34], ![17, -31, 32, 1],
          ![27, -33, 30, 3], ![18, -14, 40, 2], ![19, -26, 35, 1], ![16, -20, 38, 1],
          ![17, -20, 38, 1], ![33, -40, 25, 1], ![28, 0, 42, 14], ![18, -24, 36, 3],
          ![7, -10, 42, 1], ![40, -44, 20, 4], ![16, -23, 37, 1], ![15, -21, 38, 1],
          ![19, -27, 35, 1], ![20, -23, 37, 1], ![42, -40, 24, 2], ![25, -32, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -16, 40, 1], ![24, -32, 32, 2], ![42, -3, 39, 3], ![33, -25, 35, 1],
          ![17, -26, 36, 1], ![24, -31, 33, 1], ![40, -8, 40, 8], ![21, -33, 32, 1],
          ![22, -26, 36, 1], ![48, -30, 30, 6], ![22, -40, 27, 1], ![33, -35, 30, 1],
          ![25, -16, 40, 1], ![14, -23, 38, 1], ![22, -30, 34, 2], ![19, -27, 36, 1],
          ![19, -23, 38, 1], ![34, -32, 32, 2], ![22, -25, 37, 1], ![31, -23, 37, 1],
          ![27, -36, 30, 3], ![26, -17, 40, 1], ![12, -14, 42, 2], ![29, -16, 40, 1],
          ![36, -24, 36, 1], ![36, -32, 32, 4], ![22, -33, 33, 1], ![33, -36, 30, 3],
          ![22, -28, 36, 1], ![42, 7, 42, 7], ![16, -20, 40, 2], ![21, -35, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -32, 34, 1], ![20, -20, 40, 2], ![50, -43, 22, 1], ![12, -16, 42, 1],
          ![15, -21, 40, 1], ![24, -17, 41, 1], ![36, 36, 36, 36], ![19, -31, 35, 1],
          ![17, -13, 43, 1], ![18, -16, 42, 2], ![30, -30, 35, 1], ![15, -26, 38, 1],
          ![25, -31, 35, 1], ![18, -6, 45, 3], ![38, -26, 36, 2], ![22, -16, 42, 1],
          ![19, -22, 40, 1], ![18, -22, 40, 2], ![22, -35, 33, 1], ![11, -18, 42, 1],
          ![55, -55, 0, 11], ![26, -28, 37, 1], ![12, -18, 42, 2], ![24, -22, 40, 1],
          ![21, -30, 36, 3], ![8, 8, 48, 8], ![14, -16, 43, 1], ![26, -22, 40, 1],
          ![21, -18, 42, 1], ![29, -32, 35, 1], ![22, -18, 42, 2], ![3, 3, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -11, 45, 1], ![10, -14, 44, 2], ![14, -22, 41, 1], ![37, 37, 37, 37],
          ![22, -28, 38, 1], ![22, -30, 37, 1], ![40, -28, 36, 4], ![21, -32, 36, 1],
          ![26, -38, 32, 1], ![20, -14, 44, 2], ![27, -36, 33, 3], ![27, -28, 38, 1],
          ![26, -32, 36, 1], ![20, -25, 40, 1], ![62, -44, 20, 2], ![29, -28, 38, 1],
          ![17, -21, 42, 1], ![30, -18, 42, 6], ![22, -23, 41, 1], ![49, -31, 33, 1],
          ![25, -25, 40, 1], ![24, -33, 36, 1], ![22, -36, 34, 2], ![17, -30, 38, 1],
          ![42, -14, 42, 7], ![24, 8, 48, 4], ![21, -24, 41, 1], ![27, -23, 41, 1],
          ![21, -33, 36, 3], ![17, -20, 43, 1], ![38, -22, 40, 2], ![21, -34, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -30, 38, 1], ![38, 38, 38, 38], ![16, -23, 42, 1], ![15, -15, 45, 3],
          ![25, -22, 42, 1], ![20, -23, 42, 1], ![36, -24, 40, 4], ![21, -33, 37, 1],
          ![19, -21, 43, 1], ![20, -12, 46, 2], ![30, -11, 45, 1], ![31, -34, 36, 1],
          ![35, -35, 35, 1], ![30, -36, 35, 1], ![66, -12, 36, 6], ![29, -27, 40, 1],
          ![30, -22, 42, 1], ![70, -22, 30, 2], ![30, -33, 37, 1], ![34, -26, 40, 1],
          ![19, -17, 45, 1], ![21, -30, 39, 3], ![32, -50, 24, 2], ![21, -17, 45, 1],
          ![21, -27, 41, 1], ![24, -28, 40, 4], ![34, -31, 38, 1], ![19, -33, 38, 1],
          ![29, -43, 31, 1], ![24, -17, 45, 1], ![24, -36, 36, 2], ![35, -35, 35, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 39, 39, 39], ![28, -36, 36, 2], ![24, -41, 33, 1], ![27, -25, 42, 1],
          ![9, -2, 50, 1], ![10, -7, 49, 1], ![32, 0, 48, 16], ![45, -9, 45, 9],
          ![35, -23, 42, 1], ![24, -26, 42, 2], ![39, -18, 43, 1], ![15, -27, 42, 1],
          ![28, -30, 40, 1], ![20, -27, 42, 1], ![48, -32, 36, 2], ![31, -37, 36, 1],
          ![21, -25, 43, 1], ![30, -30, 40, 2], ![30, -18, 45, 3], ![25, -27, 42, 1],
          ![24, -38, 36, 1], ![22, -35, 38, 1], ![34, -40, 34, 2], ![33, -30, 40, 1],
          ![20, -28, 42, 1], ![60, -60, 0, 12], ![20, -37, 37, 1], ![34, -46, 30, 1],
          ![25, -37, 37, 1], ![24, -21, 45, 1], ![20, -32, 40, 2], ![26, -32, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -35, 38, 1], ![28, -44, 32, 2], ![30, -37, 37, 1], ![17, -31, 41, 1],
          ![27, -21, 45, 3], ![22, -31, 41, 1], ![44, -28, 40, 4], ![30, -28, 42, 1],
          ![31, -32, 40, 1], ![22, -20, 46, 2], ![26, -38, 37, 1], ![45, -36, 36, 3],
          ![10, -16, 48, 1], ![17, -28, 43, 1], ![30, -24, 44, 2], ![21, -30, 42, 1],
          ![22, -30, 42, 1], ![10, -10, 50, 2], ![50, -25, 40, 1], ![14, -22, 46, 1],
          ![16, -22, 46, 1], ![26, -32, 41, 1], ![60, -12, 42, 6], ![29, -47, 31, 1],
          ![36, -28, 42, 1], ![48, 8, 48, 8], ![56, -35, 35, 7], ![27, -21, 46, 1],
          ![19, -33, 41, 1], ![42, -33, 39, 3], ![34, -40, 36, 2], ![27, -41, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 41, 41, 41], ![30, -26, 44, 2], ![34, -42, 35, 1], ![17, -21, 47, 1],
          ![25, -25, 45, 1], ![88, -55, 0, 11], ![16, -4, 52, 4], ![32, -38, 38, 1],
          ![9, 9, 54, 9], ![30, -44, 34, 2], ![28, -25, 45, 1], ![34, -38, 38, 1],
          ![21, -24, 46, 1], ![26, -34, 41, 1], ![40, -24, 44, 2], ![45, -39, 36, 3],
          ![12, -20, 48, 1], ![38, -34, 40, 2], ![22, -41, 37, 1], ![21, -33, 42, 1],
          ![29, -36, 40, 1], ![34, 0, 51, 17], ![48, -26, 42, 2], ![21, -20, 48, 1],
          ![15, -15, 50, 1], ![60, -24, 40, 4], ![48, -39, 36, 3], ![27, -40, 38, 1],
          ![29, -31, 43, 1], ![26, -37, 40, 1], ![42, -34, 40, 2], ![14, -16, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -33, 42, 1], ![42, 42, 42, 42], ![41, -40, 37, 1], ![27, -20, 48, 1],
          ![31, -37, 40, 1], ![24, -21, 48, 1], ![28, -20, 48, 4], ![25, -21, 48, 1],
          ![25, -41, 38, 1], ![28, -34, 42, 2], ![34, -37, 40, 1], ![17, -25, 47, 1],
          ![27, -39, 39, 3], ![22, -35, 42, 1], ![14, -2, 54, 2], ![17, -23, 48, 1],
          ![27, -33, 43, 1], ![42, -48, 32, 2], ![24, -37, 41, 1], ![33, -51, 30, 3],
          ![17, -28, 46, 1], ![39, -26, 45, 1], ![40, -46, 34, 2], ![22, -28, 46, 1],
          ![31, -35, 42, 1], ![16, -12, 52, 4], ![22, -26, 47, 1], ![35, -43, 37, 1],
          ![15, -13, 52, 1], ![15, -22, 49, 1], ![42, -18, 48, 6], ![30, -16, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -31, 45, 1], ![54, -40, 36, 2], ![27, -38, 41, 1], ![43, 43, 43, 43],
          ![21, -35, 43, 1], ![30, -30, 45, 3], ![48, -16, 48, 8], ![65, -65, 0, 13],
          ![28, -40, 40, 1], ![20, -20, 50, 2], ![14, -18, 51, 1], ![29, -31, 45, 1],
          ![52, -38, 38, 1], ![21, -32, 45, 1], ![30, -40, 40, 2], ![31, -35, 43, 1],
          ![27, -3, 54, 3], ![22, -30, 46, 2], ![26, -32, 45, 1], ![35, -40, 40, 1],
          ![25, -41, 40, 1], ![26, -28, 47, 1], ![38, -36, 42, 2], ![33, -15, 51, 3],
          ![17, -31, 46, 1], ![32, -40, 40, 4], ![22, -31, 46, 1], ![6, -2, 56, 1],
          ![35, -21, 49, 7], ![30, -28, 47, 1], ![10, -2, 56, 2], ![29, -26, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -31, 46, 1], ![24, -16, 52, 2], ![18, -27, 48, 3], ![11, -18, 52, 1],
          ![39, -23, 48, 1], ![35, -22, 49, 1], ![44, 44, 44, 44], ![33, -20, 50, 1],
          ![24, -32, 46, 1], ![36, 0, 54, 18], ![22, -41, 41, 1], ![24, -28, 48, 1],
          ![27, -41, 41, 1], ![22, -38, 43, 1], ![22, -36, 44, 2], ![29, -32, 46, 1],
          ![27, -28, 48, 1], ![44, 8, 52, 2], ![32, -41, 41, 1], ![15, -27, 49, 1],
          ![33, -27, 48, 3], ![20, -27, 49, 1], ![48, -46, 36, 2], ![41, -38, 42, 1],
          ![27, -33, 46, 1], ![40, -40, 40, 8], ![28, -35, 45, 1], ![36, -48, 36, 3],
          ![17, -23, 51, 1], ![30, -35, 45, 1], ![42, -30, 46, 2], ![21, -34, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -30, 48, 1], ![38, -14, 52, 2], ![25, -32, 47, 1], ![77, -14, 42, 7],
          ![20, -26, 50, 1], ![30, -27, 49, 1], ![96, -60, 0, 12], ![26, -20, 52, 1],
          ![35, -35, 45, 1], ![12, -16, 54, 2], ![22, -40, 43, 1], ![21, -33, 47, 1],
          ![35, -51, 35, 1], ![18, -24, 51, 3], ![14, -22, 52, 2], ![21, -37, 45, 1],
          ![21, -27, 50, 1], ![42, -36, 44, 2], ![26, -37, 45, 1], ![37, -41, 42, 1],
          ![42, -40, 42, 1], ![34, -22, 51, 1], ![24, -42, 42, 2], ![25, -22, 52, 1],
          ![0, 12, 60, 3], ![36, -44, 40, 4], ![22, -20, 53, 1], ![50, -38, 42, 1],
          ![15, -21, 53, 1], ![37, -40, 43, 1], ![34, -42, 42, 2], ![15, -18, 54, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -43, 42, 1], ![42, -50, 36, 2], ![10, -16, 55, 1], ![30, -46, 40, 1],
          ![19, -33, 48, 1], ![22, -33, 48, 1], ![24, -32, 48, 4], ![41, -34, 46, 1],
          ![21, -37, 46, 1], ![42, -24, 50, 2], ![54, 9, 54, 9], ![11, -17, 55, 1],
          ![17, -25, 52, 1], ![36, -43, 42, 1], ![46, 46, 46, 46], ![21, -25, 52, 1],
          ![39, -41, 43, 1], ![30, -42, 42, 6], ![12, -11, 57, 1], ![19, -23, 53, 1],
          ![31, -47, 40, 1], ![25, -32, 49, 1], ![20, -34, 48, 2], ![17, -26, 52, 1],
          ![31, -50, 38, 1], ![56, -4, 52, 4], ![24, -23, 53, 1], ![22, -26, 52, 1],
          ![45, -51, 36, 3], ![30, -32, 49, 1], ![70, -70, 0, 14], ![21, -35, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -30, 50, 1], ![30, -30, 50, 2], ![38, 0, 57, 19], ![9, 0, 60, 3],
          ![27, -35, 48, 1], ![33, -40, 45, 1], ![64, -40, 40, 8], ![17, -25, 53, 1],
          ![29, -51, 38, 1], ![44, -36, 46, 2], ![24, -41, 45, 1], ![19, -32, 50, 1],
          ![21, -32, 50, 1], ![32, -23, 53, 1], ![18, 0, 60, 6], ![25, -36, 48, 1],
          ![20, -28, 52, 1], ![48, -52, 36, 2], ![15, -26, 53, 1], ![47, 47, 47, 47],
          ![29, -36, 48, 1], ![21, -30, 51, 3], ![28, -32, 50, 2], ![26, -28, 52, 1],
          ![27, -45, 43, 1], ![36, -48, 40, 4], ![26, -42, 45, 1], ![31, -45, 43, 1],
          ![37, -46, 42, 1], ![14, -22, 55, 1], ![42, -24, 52, 2], ![30, -28, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -24, 54, 3], ![38, -46, 42, 2], ![30, -47, 42, 1], ![17, -13, 58, 1],
          ![28, -50, 40, 1], ![70, -14, 49, 7], ![44, -48, 40, 4], ![27, -24, 54, 3],
          ![35, -47, 42, 1], ![4, 4, 62, 2], ![17, -28, 53, 1], ![39, -36, 48, 1],
          ![31, -49, 41, 1], ![22, -40, 47, 1], ![22, -20, 56, 2], ![29, -38, 48, 1],
          ![27, -30, 52, 1], ![24, -20, 56, 2], ![60, -51, 36, 3], ![19, -33, 51, 1],
          ![17, -31, 52, 1], ![20, -37, 49, 1], ![32, -34, 50, 2], ![55, -11, 55, 11],
          ![31, -42, 46, 1], ![48, 48, 48, 48], ![28, -35, 50, 1], ![50, -22, 52, 1],
          ![27, -31, 52, 1], ![30, -37, 49, 1], ![18, -22, 56, 2], ![21, -22, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -16, 58, 1], ![30, -26, 54, 2], ![24, -43, 46, 1], ![24, -36, 50, 1],
          ![27, -39, 48, 3], ![22, -30, 53, 1], ![24, -8, 60, 4], ![22, -40, 48, 1],
          ![25, -25, 55, 1], ![32, -46, 44, 2], ![15, -26, 55, 1], ![54, -18, 54, 9],
          ![46, -32, 50, 1], ![31, -34, 51, 1], ![30, -52, 40, 2], ![21, -33, 52, 1],
          ![21, -37, 50, 1], ![30, -22, 56, 2], ![104, -65, 0, 13], ![27, -50, 42, 1],
          ![21, -24, 56, 1], ![40, -37, 49, 1], ![36, -48, 42, 6], ![25, -41, 48, 1],
          ![36, -40, 48, 1], ![28, -40, 48, 4], ![30, -33, 52, 1], ![29, -31, 53, 1],
          ![25, -43, 47, 1], ![42, -39, 48, 3], ![34, -62, 32, 2], ![37, -58, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 49, 49, 49], ![22, -34, 52, 2], ![16, -23, 57, 1], ![40, -36, 50, 1],
          ![35, -41, 48, 1], ![20, -23, 57, 1], ![4, 4, 64, 4], ![17, -26, 56, 1],
          ![21, -30, 54, 3], ![48, -34, 50, 2], ![26, -47, 45, 1], ![21, -37, 51, 1],
          ![15, -15, 60, 1], ![24, -33, 53, 1], ![22, -14, 60, 2], ![15, -15, 60, 3],
          ![25, -17, 59, 1], ![50, -52, 40, 2], ![32, -53, 41, 1], ![27, -46, 46, 1],
          ![19, -27, 56, 1], ![37, -36, 51, 1], ![28, -26, 56, 2], ![27, -43, 48, 1],
          ![36, -24, 56, 1], ![36, -48, 44, 4], ![24, -15, 60, 3], ![31, -23, 57, 1],
          ![21, -25, 57, 1], ![27, -38, 51, 1], ![24, -36, 52, 2], ![17, -28, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -28, 56, 1], ![36, -12, 60, 6], ![60, -47, 42, 1], ![40, -52, 42, 1],
          ![37, -35, 52, 1], ![30, -42, 49, 1], ![40, -24, 56, 8], ![49, -21, 56, 7],
          ![39, -37, 51, 1], ![32, -14, 60, 2], ![26, -35, 53, 1], ![27, -35, 53, 1],
          ![45, -45, 45, 9], ![27, -46, 47, 1], ![30, -44, 48, 2], ![31, -25, 57, 1],
          ![15, -27, 57, 1], ![38, -26, 56, 2], ![20, -27, 57, 1], ![27, -33, 54, 3],
          ![29, -31, 55, 1], ![39, -38, 51, 1], ![60, -32, 50, 2], ![25, -38, 52, 1],
          ![11, 11, 66, 11], ![28, -44, 48, 4], ![7, -10, 63, 1], ![15, -20, 60, 1],
          ![24, -42, 50, 1], ![30, -36, 53, 1], ![6, 6, 66, 6], ![29, -42, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -35, 53, 1], ![30, -34, 54, 2], ![36, -45, 48, 1], ![19, -26, 58, 1],
          ![20, -26, 58, 1], ![75, -48, 39, 3], ![20, -20, 60, 4], ![25, -46, 48, 1],
          ![31, -49, 46, 1], ![44, -26, 56, 2], ![20, -21, 60, 1], ![39, -28, 56, 1],
          ![49, -43, 48, 1], ![30, -28, 57, 1], ![42, -54, 42, 2], ![39, -31, 55, 1],
          ![51, 51, 51, 51], ![38, -42, 50, 2], ![22, -38, 53, 1], ![19, -32, 56, 1],
          ![22, -40, 52, 1], ![27, -38, 53, 1], ![22, -36, 54, 2], ![27, -21, 60, 3],
          ![39, -46, 48, 1], ![88, -16, 48, 8], ![27, -18, 61, 1], ![19, -28, 58, 1],
          ![29, -21, 60, 1], ![31, -42, 51, 1], ![28, -32, 56, 2], ![33, -20, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -28, 58, 1], ![30, -32, 56, 2], ![42, 0, 63, 21], ![17, -31, 57, 1],
          ![59, -41, 48, 1], ![22, -31, 57, 1], ![28, -40, 52, 4], ![27, -33, 56, 1],
          ![46, -42, 50, 1], ![60, -66, 30, 6], ![50, -50, 45, 1], ![27, -31, 57, 1],
          ![15, -27, 59, 1], ![39, -42, 51, 1], ![22, -24, 60, 2], ![21, -34, 56, 1],
          ![32, -28, 58, 1], ![18, -2, 66, 2], ![26, -40, 53, 1], ![26, -34, 56, 1],
          ![63, -60, 36, 3], ![25, -32, 57, 1], ![44, -56, 42, 2], ![37, -43, 51, 1],
          ![30, -42, 52, 1], ![52, 52, 52, 52], ![14, -23, 61, 1], ![36, -48, 48, 3],
          ![25, -25, 60, 1], ![30, -32, 57, 1], ![10, -14, 64, 2], ![21, -33, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -26, 60, 1], ![34, -42, 52, 2], ![20, -31, 58, 1], ![29, -37, 55, 1],
          ![25, -43, 52, 1], ![24, -31, 58, 1], ![60, -12, 60, 12], ![25, -26, 60, 1],
          ![47, -40, 52, 1], ![112, -70, 0, 14], ![30, -33, 57, 1], ![27, -20, 62, 1],
          ![22, -36, 56, 1], ![72, -45, 45, 9], ![60, -44, 48, 2], ![35, -43, 52, 1],
          ![27, -36, 56, 1], ![24, -36, 56, 2], ![26, -24, 61, 1], ![45, -47, 49, 1],
          ![36, -50, 48, 1], ![34, -47, 50, 1], ![24, -6, 66, 2], ![39, -41, 53, 1],
          ![33, -45, 51, 3], ![40, -24, 60, 4], ![27, -46, 51, 1], ![21, -35, 57, 1],
          ![44, -46, 50, 1], ![26, -37, 56, 1], ![32, -44, 52, 2], ![51, -48, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -35, 57, 1], ![40, -56, 44, 2], ![22, -26, 61, 1], ![53, 53, 53, 53],
          ![31, -37, 56, 1], ![26, -45, 52, 1], ![80, -80, 0, 16], ![69, -41, 48, 1],
          ![39, -31, 58, 1], ![18, -24, 62, 2], ![18, -21, 63, 3], ![19, -27, 61, 1],
          ![29, -47, 51, 1], ![30, -56, 45, 1], ![30, -16, 64, 2], ![29, -38, 56, 1],
          ![37, -43, 53, 1], ![54, -48, 48, 6], ![25, -32, 59, 1], ![31, -23, 62, 1],
          ![32, -38, 56, 1], ![33, -40, 55, 1], ![20, -30, 60, 2], ![25, -30, 60, 1],
          ![34, -38, 56, 1], ![36, -28, 60, 4], ![22, -35, 58, 1], ![25, -41, 55, 1],
          ![24, -30, 60, 3], ![26, -35, 58, 1], ![52, -56, 44, 2], ![19, -31, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -30, 60, 1], ![18, -26, 62, 2], ![26, -45, 53, 1], ![30, -30, 60, 3],
          ![35, -49, 49, 7], ![29, -28, 61, 1], ![60, -48, 48, 4], ![25, -47, 52, 1],
          ![20, -36, 58, 1], ![44, 0, 66, 22], ![26, -38, 57, 1], ![7, -8, 68, 1],
          ![37, -56, 46, 1], ![36, -45, 53, 1], ![54, 54, 54, 54], ![29, -36, 58, 1],
          ![24, -32, 60, 1], ![20, -32, 60, 2], ![42, -48, 51, 1], ![37, -35, 58, 1],
          ![37, -55, 47, 1], ![27, -24, 63, 3], ![30, -44, 54, 2], ![29, -32, 60, 1],
          ![20, -28, 62, 1], ![80, -16, 56, 8], ![34, -46, 53, 1], ![31, -48, 52, 1],
          ![22, -16, 66, 1], ![15, -26, 63, 1], ![30, -54, 48, 2], ![26, -28, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![57, -39, 54, 3], ![32, -48, 52, 2], ![42, -20, 63, 1], ![21, -17, 66, 1],
          ![15, -21, 65, 1], ![45, -52, 49, 1], ![56, -44, 52, 4], ![27, -33, 60, 3],
          ![36, -32, 60, 1], ![28, -16, 66, 2], ![45, -32, 59, 1], ![21, 0, 70, 7],
          ![29, -42, 56, 1], ![21, -32, 61, 1], ![22, -34, 60, 2], ![37, -55, 48, 1],
          ![45, -51, 50, 1], ![30, -42, 56, 2], ![18, -27, 63, 3], ![22, -30, 62, 1],
          ![1, 1, 71, 1], ![17, -16, 67, 1], ![38, -52, 50, 2], ![36, -42, 56, 1],
          ![25, -37, 59, 1], ![12, 12, 72, 12], ![22, -28, 63, 1], ![37, -25, 63, 1],
          ![29, -43, 56, 1], ![24, -33, 61, 1], ![38, -42, 56, 2], ![32, -50, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -56, 48, 1], ![10, -14, 68, 2], ![34, -32, 61, 1], ![33, -45, 55, 1],
          ![33, -27, 63, 3], ![29, -52, 51, 1], ![60, -52, 48, 4], ![26, -40, 58, 1],
          ![24, -36, 60, 1], ![20, -14, 68, 2], ![32, -33, 61, 1], ![15, -21, 66, 3],
          ![35, -35, 60, 1], ![26, -34, 61, 1], ![58, -46, 52, 2], ![30, -36, 60, 1],
          ![14, -22, 66, 1], ![30, -26, 64, 2], ![34, -28, 63, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Witnesses :
    Fin 39 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block038Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034_checked :
    ∀ b : Fin 39,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Block038_checked

/-- The checked finite certificate for representative 034. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative034_checked

/-- Escalation code for representative 035. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 3, 8)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 035. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 0, 1], ![6, 0, 0, 2], ![1, 1, 3, 1], ![9, 0, 0, 3], ![2, 0, 4, 1],
          ![4, 3, 4, 1], ![12, 0, 0, 4], ![4, -1, 5, 1], ![4, -4, 4, 1], ![2, 2, 6, 2],
          ![4, -1, 6, 1], ![5, -2, 6, 1], ![3, -3, 6, 1], ![-1, 9, 5, 1], ![18, 0, 0, 6],
          ![8, -4, 6, 1], ![3, 0, 8, 1], ![4, 0, 8, 2], ![6, -1, 8, 1], ![21, 0, 0, 7],
          ![5, -7, 6, 1], ![3, 3, 9, 3], ![8, 6, 8, 2], ![5, -5, 8, 1], ![11, -10, 4, 1],
          ![24, 0, 0, 8], ![4, -1, 10, 1], ![4, -2, 10, 1], ![5, -7, 8, 1],
          ![3, 1, 11, 1], ![8, -2, 10, 2], ![4, -1, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 035. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, 0, 0, 9], ![8, -8, 8, 2], ![3, -3, 11, 1], ![5, -6, 10, 1], ![4, -4, 11, 1],
          ![14, -1, 10, 1], ![4, 4, 12, 4], ![6, 0, 12, 3], ![3, 4, 13, 1],
          ![8, -2, 12, 2], ![13, -3, 11, 1], ![10, -6, 11, 1], ![11, -10, 9, 1],
          ![3, 9, 13, 1], ![10, -4, 12, 2], ![8, -8, 11, 1], ![33, 0, 0, 11],
          ![6, -6, 12, 2], ![12, 9, 12, 3], ![4, -2, 14, 1], ![9, -11, 10, 1],
          ![3, 5, 15, 1], ![-2, 18, 10, 2], ![4, -4, 14, 1], ![9, -12, 10, 1],
          ![36, 0, 0, 12], ![6, -5, 14, 1], ![9, -14, 9, 1], ![13, -15, 8, 1],
          ![14, 3, 14, 1], ![16, -8, 12, 2], ![6, -9, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 035. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -16, 8, 1], ![6, 0, 16, 2], ![16, 3, 14, 1], ![39, 0, 0, 13], ![12, -3, 15, 3],
          ![1, 1, 17, 1], ![8, 0, 16, 4], ![6, -7, 15, 1], ![8, -4, 16, 1],
          ![12, -2, 16, 2], ![11, -7, 15, 1], ![12, -12, 12, 3], ![5, -6, 16, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 035. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Block002_checked

/-- The checked finite certificate for representative 035. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative035_checked

/-- Escalation code for representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 3, 9)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 0, 1], ![6, 0, 0, 2], ![6, -3, -1, 1], ![9, 0, 0, 3], ![1, 1, 4, 1],
          ![4, -1, 4, 1], ![12, 0, 0, 4], ![5, -3, 4, 1], ![5, -1, 5, 1],
          ![12, -6, -2, 2], ![4, -5, 4, 1], ![3, -2, 6, 1], ![5, -6, 4, 1],
          ![6, -3, 6, 1], ![18, 0, 0, 6], ![10, 0, 6, 1], ![3, -3, 7, 1], ![2, 2, 8, 2],
          ![8, -3, 7, 1], ![21, 0, 0, 7], ![3, -3, 8, 1], ![18, -9, -3, 3],
          ![8, -2, 8, 2], ![6, -8, 6, 1], ![1, 3, 10, 1], ![24, 0, 0, 8], ![8, -10, 5, 1],
          ![5, -1, 10, 1], ![4, -2, 10, 1], ![1, 2, 11, 1], ![10, -6, 8, 2],
          ![9, -2, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, 0, 0, 9], ![10, -2, 10, 2], ![9, -10, 7, 1], ![5, -3, 11, 1], ![5, -6, 10, 1],
          ![8, -11, 7, 1], ![24, -12, -4, 4], ![3, 3, 12, 3], ![9, -7, 10, 1],
          ![8, -10, 8, 2], ![10, -5, 11, 1], ![14, -6, 10, 1], ![11, -1, 12, 1],
          ![4, -5, 12, 1], ![6, -4, 12, 2], ![3, -3, 13, 1], ![33, 0, 0, 11],
          ![10, -12, 8, 2], ![12, -3, 12, 3], ![11, -6, 12, 1], ![9, -7, 12, 1],
          ![10, -11, 10, 1], ![12, -6, 12, 2], ![13, -3, 13, 1], ![11, -13, 9, 1],
          ![36, 0, 0, 12], ![13, -10, 11, 1], ![15, -13, 9, 1], ![14, -12, 10, 1],
          ![8, -8, 13, 1], ![20, 0, 12, 2], ![9, -6, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -6, 14, 1], ![6, -6, 14, 2], ![14, -17, 7, 1], ![39, 0, 0, 13],
          ![15, -9, 12, 3], ![5, -6, 15, 1], ![4, 4, 16, 4], ![15, -13, 11, 1],
          ![13, -15, 10, 1], ![16, -6, 14, 2], ![8, -13, 12, 1], ![15, -3, 15, 3],
          ![9, -10, 14, 1], ![10, -15, 11, 1], ![42, 0, 0, 14], ![19, -21, 4, 1],
          ![9, -11, 14, 1], ![6, -6, 16, 2], ![18, -13, 12, 1], ![13, -13, 13, 1],
          ![6, -8, 16, 1], ![0, 4, 19, 1], ![36, -18, -6, 6], ![11, -19, 9, 1],
          ![9, -11, 15, 1], ![16, -4, 16, 4], ![4, 0, 19, 1], ![15, -8, 16, 1],
          ![8, -10, 16, 1], ![12, -15, 12, 3], ![12, -16, 12, 2], ![13, -10, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -3, 19, 1], ![2, 6, 20, 2], ![16, -12, 15, 1], ![9, -15, 14, 1],
          ![13, -20, 10, 1], ![9, -10, 17, 1], ![48, 0, 0, 16], ![13, -12, 16, 1],
          ![9, -6, 18, 3], ![16, -20, 10, 2], ![10, -13, 16, 1], ![15, -16, 14, 1],
          ![13, -11, 17, 1], ![13, -18, 13, 1], ![10, -2, 20, 2], ![15, -18, 12, 3],
          ![19, -16, 14, 1], ![8, -4, 20, 2], ![11, -8, 19, 1], ![51, 0, 0, 17],
          ![9, -6, 20, 1], ![42, -21, -7, 7], ![2, 4, 22, 2], ![11, -17, 15, 1],
          ![4, 0, 22, 1], ![20, -12, 16, 4], ![18, -9, 18, 3], ![11, -19, 14, 1],
          ![4, -2, 22, 1], ![10, -11, 19, 1], ![18, -4, 20, 2], ![9, -2, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -5, 21, 1], ![54, 0, 0, 18], ![24, -16, 15, 1], ![10, -10, 20, 1],
          ![17, -17, 16, 1], ![18, -17, 16, 1], ![20, -4, 20, 4], ![9, -11, 20, 1],
          ![6, -6, 22, 1], ![18, -20, 14, 2], ![20, -11, 19, 1], ![11, -6, 22, 1],
          ![30, 0, 18, 3], ![8, -10, 21, 1], ![10, -6, 22, 2], ![14, -12, 20, 1],
          ![57, 0, 0, 19], ![10, -12, 20, 2], ![14, -21, 15, 1], ![9, -9, 21, 3],
          ![13, -20, 16, 1], ![16, -7, 22, 1], ![16, -22, 14, 2], ![18, -20, 16, 1],
          ![15, -23, 14, 1], ![48, -24, -8, 8], ![15, -16, 19, 1], ![19, -7, 22, 1],
          ![18, -8, 22, 1], ![8, -11, 22, 1], ![6, 6, 24, 6], ![15, -15, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -11, 22, 1], ![18, -14, 20, 2], ![19, -20, 17, 1], ![11, -12, 22, 1],
          ![14, -16, 20, 1], ![24, -9, 21, 3], ![16, -20, 16, 4], ![6, -8, 24, 1],
          ![16, -12, 22, 1], ![20, -10, 22, 2], ![14, -17, 20, 1], ![11, -19, 19, 1],
          ![23, -15, 20, 1], ![16, -19, 19, 1], ![28, -12, 20, 2], ![19, -17, 20, 1],
          ![63, 0, 0, 21], ![22, -2, 24, 2], ![21, -22, 17, 1], ![9, -15, 22, 1],
          ![13, -23, 17, 1], ![14, -15, 22, 1], ![8, -10, 24, 2], ![9, -9, 24, 3],
          ![17, -17, 21, 1], ![12, -8, 24, 4], ![14, -21, 19, 1], ![19, -15, 22, 1],
          ![23, -23, 17, 1], ![8, -10, 25, 1], ![6, -6, 26, 2], ![18, -16, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -17, 22, 1], ![66, 0, 0, 22], ![54, -27, -9, 9], ![11, -8, 26, 1],
          ![15, -13, 24, 1], ![14, -21, 20, 1], ![20, -24, 16, 4], ![13, -18, 22, 1],
          ![15, -8, 26, 1], ![24, -6, 24, 6], ![15, -20, 21, 1], ![10, -10, 26, 1],
          ![9, -15, 24, 1], ![16, -12, 25, 1], ![22, -12, 24, 2], ![26, -16, 22, 1],
          ![19, -22, 20, 1], ![18, -14, 24, 2], ![16, -24, 19, 1], ![69, 0, 0, 23],
          ![18, -24, 18, 3], ![27, -32, 11, 1], ![20, -22, 20, 2], ![7, 7, 28, 7],
          ![25, -5, 26, 1], ![24, -12, 24, 4], ![17, -22, 21, 1], ![3, 9, 30, 3],
          ![15, -15, 25, 1], ![8, -11, 27, 1], ![26, -6, 26, 2], ![28, -18, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -18, 24, 1], ![22, -26, 18, 2], ![15, -16, 25, 1], ![21, -21, 22, 1],
          ![35, -21, 19, 1], ![20, -26, 19, 1], ![72, 0, 0, 24], ![11, -19, 24, 1],
          ![13, -15, 26, 1], ![26, -20, 22, 2], ![24, -26, 19, 1], ![23, -30, 16, 1],
          ![23, -25, 20, 1], ![24, -30, 15, 3], ![30, -26, 18, 2], ![14, -20, 24, 1],
          ![21, -17, 25, 1], ![28, -24, 20, 2], ![15, -8, 29, 1], ![19, -20, 24, 1],
          ![30, -16, 24, 1], ![9, -10, 29, 1], ![16, -16, 26, 2], ![15, -21, 24, 1],
          ![15, -3, 30, 3], ![40, 0, 24, 4], ![30, -25, 20, 1], ![11, -18, 26, 1],
          ![5, -5, 31, 1], ![15, -20, 25, 1], ![18, -12, 28, 2], ![12, -6, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -25, 22, 1], ![20, -12, 28, 2], ![20, -20, 25, 1], ![29, -17, 25, 1],
          ![8, -10, 30, 1], ![16, -17, 27, 1], ![12, -12, 28, 4], ![15, -23, 24, 1],
          ![19, -21, 25, 1], ![28, -34, 14, 2], ![3, 6, 33, 3], ![15, -20, 26, 1],
          ![21, -23, 24, 1], ![16, -22, 25, 1], ![78, 0, 0, 26], ![9, -12, 30, 1],
          ![16, -24, 24, 1], ![30, -18, 24, 6], ![28, -7, 28, 7], ![21, -27, 22, 1],
          ![21, -24, 24, 1], ![29, -30, 19, 1], ![10, -12, 30, 2], ![11, -7, 32, 1],
          ![23, -30, 20, 1], ![8, 8, 32, 8], ![26, -27, 22, 1], ![29, -21, 25, 1],
          ![27, -6, 30, 3], ![19, -20, 27, 1], ![30, -26, 22, 2], ![19, -31, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -20, 26, 1], ![26, -30, 20, 2], ![66, -33, -11, 11], ![81, 0, 0, 27],
          ![9, -10, 32, 1], ![10, -13, 31, 1], ![32, -12, 28, 4], ![21, -21, 27, 1],
          ![21, -23, 26, 1], ![16, -26, 24, 2], ![16, -22, 27, 1], ![15, -16, 30, 1],
          ![13, -11, 32, 1], ![26, -33, 19, 1], ![30, -6, 30, 6], ![11, -19, 29, 1],
          ![11, -17, 30, 1], ![18, -20, 28, 2], ![10, -15, 31, 1], ![13, -15, 31, 1],
          ![29, -32, 20, 1], ![27, -30, 21, 3], ![20, -30, 22, 2], ![13, -13, 32, 1],
          ![14, -6, 34, 1], ![84, 0, 0, 28], ![30, -23, 26, 1], ![23, -25, 26, 1],
          ![21, -27, 25, 1], ![18, -13, 32, 1], ![38, -42, 8, 2], ![34, -32, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -9, 33, 3], ![18, -22, 28, 2], ![5, -6, 35, 1], ![19, -21, 29, 1],
          ![17, -17, 31, 1], ![18, -17, 31, 1], ![12, -12, 32, 4], ![15, -18, 30, 3],
          ![15, -20, 30, 1], ![36, -26, 24, 2], ![16, -18, 31, 1], ![9, -11, 34, 1],
          ![23, -35, 20, 1], ![16, -26, 27, 1], ![26, -26, 26, 2], ![18, -16, 32, 1],
          ![87, 0, 0, 29], ![12, -16, 32, 2], ![24, -33, 21, 3], ![19, -21, 30, 1],
          ![21, -28, 26, 1], ![28, -27, 26, 1], ![0, 8, 38, 2], ![19, -17, 32, 1],
          ![14, -22, 30, 1], ![72, -36, -12, 12], ![16, -24, 29, 1], ![19, -22, 30, 1],
          ![25, -23, 29, 1], ![20, -20, 31, 1], ![22, -38, 18, 2], ![10, -8, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -8, 36, 1], ![18, -22, 30, 2], ![23, -20, 31, 1], ![9, -5, 37, 1],
          ![9, 9, 36, 9], ![23, -28, 27, 1], ![32, -8, 32, 8], ![20, -30, 26, 1],
          ![19, -11, 35, 1], ![8, 0, 38, 2], ![13, -18, 33, 1], ![27, -21, 30, 3],
          ![10, -16, 34, 1], ![19, -32, 25, 1], ![30, -16, 32, 2], ![41, -27, 25, 1],
          ![35, -28, 26, 1], ![16, -20, 32, 2], ![16, -23, 31, 1], ![15, -25, 30, 1],
          ![35, -21, 28, 7], ![20, -23, 31, 1], ![24, -30, 24, 6], ![21, -21, 32, 1],
          ![13, -15, 35, 1], ![24, -32, 24, 4], ![24, -30, 27, 1], ![11, -18, 34, 1],
          ![11, -13, 36, 1], ![30, -15, 33, 3], ![26, -20, 32, 2], ![20, -26, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![93, 0, 0, 31], ![10, -6, 38, 2], ![20, -28, 29, 1], ![11, -19, 34, 1],
          ![15, -25, 31, 1], ![18, -25, 31, 1], ![4, 12, 40, 4], ![13, -8, 38, 1],
          ![42, -18, 30, 3], ![32, -24, 30, 2], ![28, -31, 27, 1], ![21, -19, 34, 1],
          ![14, -20, 34, 1], ![24, -27, 30, 1], ![18, -30, 28, 2], ![33, -3, 36, 3],
          ![19, -20, 34, 1], ![26, -40, 20, 2], ![19, -12, 37, 1], ![27, -12, 36, 1],
          ![13, -23, 33, 1], ![78, -39, -13, 13], ![18, -20, 34, 2], ![19, -25, 32, 1],
          ![17, -27, 31, 1], ![96, 0, 0, 32], ![12, -15, 36, 3], ![35, -7, 35, 7],
          ![9, -15, 37, 1], ![18, -17, 36, 1], ![26, -24, 32, 2], ![16, -26, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -18, 36, 1], ![18, -12, 36, 6], ![16, -28, 31, 1], ![13, -13, 38, 1],
          ![19, -15, 37, 1], ![28, -27, 31, 1], ![32, -40, 20, 4], ![15, -21, 35, 1],
          ![9, -11, 39, 1], ![20, -26, 32, 2], ![20, -23, 34, 1], ![11, -17, 37, 1],
          ![9, -9, 39, 3], ![25, -6, 39, 1], ![30, -32, 28, 2], ![27, -17, 36, 1],
          ![16, -24, 34, 1], ![26, -22, 34, 2], ![20, -31, 30, 1], ![99, 0, 0, 33],
          ![18, -28, 32, 1], ![21, -22, 35, 1], ![26, -36, 26, 2], ![33, -15, 36, 1],
          ![23, -28, 32, 1], ![20, -4, 40, 4], ![24, -22, 35, 1], ![19, -25, 34, 1],
          ![26, -24, 34, 1], ![25, -30, 31, 1], ![30, -36, 24, 6], ![25, -20, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -32, 30, 1], ![38, -32, 28, 2], ![28, -30, 31, 1], ![15, -26, 34, 1],
          ![17, -22, 36, 1], ![36, -9, 36, 9], ![16, -8, 40, 4], ![13, -18, 38, 1],
          ![16, -12, 40, 1], ![22, -16, 38, 2], ![23, -28, 33, 1], ![18, -18, 38, 1],
          ![15, -25, 35, 1], ![18, -25, 35, 1], ![102, 0, 0, 34], ![19, -35, 29, 1],
          ![33, -18, 36, 3], ![18, -12, 40, 2], ![19, -16, 39, 1], ![21, -21, 37, 1],
          ![29, -26, 34, 1], ![27, -32, 31, 1], ![84, -42, -14, 14], ![27, -21, 36, 3],
          ![16, -28, 34, 1], ![4, 8, 44, 4], ![20, -33, 31, 1], ![52, -32, 26, 1],
          ![38, -28, 32, 1], ![16, -18, 39, 1], ![22, -34, 30, 2], ![13, -23, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -32, 32, 1], ![8, 0, 44, 2], ![30, -33, 30, 3], ![11, -19, 39, 1],
          ![31, -31, 32, 1], ![16, -19, 39, 1], ![40, -24, 32, 8], ![11, -17, 40, 1],
          ![20, -16, 40, 1], ![36, -18, 36, 6], ![16, -17, 40, 1], ![21, -19, 39, 1],
          ![9, -12, 42, 1], ![4, -5, 44, 1], ![22, -38, 28, 2], ![15, -15, 41, 1],
          ![29, -27, 35, 1], ![8, -4, 44, 2], ![20, -35, 31, 1], ![13, -23, 38, 1],
          ![39, -9, 39, 3], ![14, -21, 39, 1], ![20, -22, 38, 2], ![24, -10, 42, 1],
          ![41, -17, 37, 1], ![36, -8, 40, 4], ![20, -31, 34, 1], ![33, -39, 27, 3],
          ![23, -15, 41, 1], ![28, -35, 28, 7], ![18, -4, 44, 2], ![27, -27, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -28, 36, 1], ![26, -10, 42, 2], ![20, -30, 35, 1], ![31, -37, 30, 1],
          ![18, -20, 40, 1], ![28, -23, 38, 1], ![108, 0, 0, 36], ![26, -28, 36, 1],
          ![15, -23, 39, 1], ![48, -32, 30, 2], ![14, -21, 40, 1], ![23, -20, 40, 1],
          ![23, -37, 31, 1], ![39, -30, 33, 3], ![20, -20, 40, 2], ![18, -16, 42, 1],
          ![33, -33, 33, 1], ![34, -34, 32, 2], ![16, -24, 39, 1], ![14, -22, 40, 1],
          ![11, 11, 44, 11], ![24, -21, 40, 1], ![36, -34, 32, 2], ![25, -21, 40, 1],
          ![45, -39, 27, 3], ![40, -8, 40, 8], ![30, -31, 35, 1], ![21, -17, 42, 1],
          ![31, -27, 37, 1], ![36, -17, 40, 1], ![18, -22, 40, 2], ![42, -36, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -28, 36, 1], ![12, -12, 44, 2], ![36, -26, 37, 1], ![111, 0, 0, 37],
          ![29, -37, 32, 1], ![8, -7, 46, 1], ![36, -40, 28, 4], ![18, -28, 38, 1],
          ![35, -33, 34, 1], ![40, -22, 38, 2], ![24, -24, 39, 3], ![23, -28, 38, 1],
          ![18, -32, 36, 1], ![24, -30, 37, 1], ![22, -12, 44, 2], ![28, -38, 32, 1],
          ![19, -20, 42, 1], ![60, 0, 36, 6], ![18, -25, 40, 1], ![27, -32, 36, 1],
          ![35, -21, 40, 1], ![29, -30, 37, 1], ![16, -20, 42, 2], ![23, -31, 37, 1],
          ![21, -14, 42, 7], ![20, -12, 44, 4], ![36, -24, 39, 1], ![15, -26, 40, 1],
          ![27, -18, 42, 3], ![20, -28, 39, 1], ![28, -24, 40, 2], ![16, -22, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -35, 35, 1], ![114, 0, 0, 38], ![28, -38, 33, 1], ![30, -18, 42, 3],
          ![21, -22, 42, 1], ![30, -25, 40, 1], ![20, -24, 40, 4], ![19, -27, 40, 1],
          ![13, -23, 42, 1], ![28, -42, 30, 2], ![18, -23, 42, 1], ![39, -22, 40, 1],
          ![29, -26, 40, 1], ![31, -44, 29, 1], ![18, -18, 42, 6], ![11, -19, 44, 1],
          ![23, -23, 42, 1], ![26, -40, 32, 2], ![36, -33, 36, 1], ![26, -38, 34, 1],
          ![25, -35, 36, 1], ![42, -51, 21, 3], ![32, -14, 44, 2], ![21, -37, 35, 1],
          ![30, -38, 34, 1], ![32, -44, 28, 4], ![26, -37, 35, 1], ![19, -17, 45, 1],
          ![17, -27, 41, 1], ![11, -12, 47, 1], ![36, -40, 32, 2], ![35, -42, 28, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![117, 0, 0, 39], ![30, -46, 28, 2], ![14, -21, 44, 1], ![23, -33, 38, 1],
          ![36, -38, 34, 1], ![20, -15, 46, 1], ![96, -48, -16, 16], ![45, -27, 36, 9],
          ![18, -30, 40, 1], ![30, -32, 38, 2], ![28, -8, 47, 1], ![23, -30, 40, 1],
          ![23, -37, 36, 1], ![24, -21, 44, 1], ![38, -14, 44, 2], ![27, -37, 36, 1],
          ![17, -17, 46, 1], ![36, -16, 44, 2], ![15, -18, 45, 3], ![19, -27, 42, 1],
          ![19, -31, 40, 1], ![20, -20, 45, 1], ![16, -22, 44, 2], ![21, -33, 39, 1],
          ![35, -31, 39, 1], ![12, 12, 48, 12], ![23, -20, 45, 1], ![26, -38, 36, 1],
          ![20, -18, 46, 1], ![31, -36, 37, 1], ![30, -30, 40, 2], ![29, -31, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -32, 40, 1], ![26, -22, 44, 2], ![30, -33, 39, 1], ![24, -32, 40, 1],
          ![45, -39, 33, 3], ![14, -17, 47, 1], ![36, -28, 40, 4], ![13, -20, 46, 1],
          ![15, -20, 46, 1], ![38, -40, 34, 2], ![14, -25, 44, 1], ![39, -45, 30, 3],
          ![19, -25, 44, 1], ![13, -18, 47, 1], ![22, -24, 44, 2], ![25, -41, 35, 1],
          ![19, -35, 39, 1], ![28, -32, 40, 2], ![24, -35, 39, 1], ![30, -18, 46, 1],
          ![40, -30, 40, 1], ![36, -27, 42, 1], ![48, -18, 42, 6], ![20, -26, 44, 1],
          ![29, -35, 39, 1], ![32, -40, 32, 8], ![42, -21, 42, 7], ![36, -32, 40, 1],
          ![17, -22, 46, 1], ![24, -39, 36, 3], ![12, -16, 48, 2], ![33, -40, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![123, 0, 0, 41], ![32, -24, 44, 2], ![34, -35, 39, 1], ![21, -33, 41, 1],
          ![9, -15, 49, 1], ![44, -11, 44, 11], ![40, -20, 44, 4], ![23, -35, 40, 1],
          ![45, -9, 45, 9], ![28, -34, 40, 2], ![16, -21, 47, 1], ![16, -28, 44, 1],
          ![19, -15, 49, 1], ![31, -48, 31, 1], ![22, -38, 38, 2], ![27, -30, 42, 3],
          ![24, -32, 42, 1], ![46, -30, 40, 2], ![26, -23, 46, 1], ![20, -36, 40, 1],
          ![26, -28, 44, 1], ![102, -51, -17, 17], ![32, -38, 38, 2], ![29, -32, 42, 1],
          ![23, -41, 37, 1], ![56, -24, 40, 4], ![30, -45, 33, 3], ![23, -33, 42, 1],
          ![30, -36, 40, 1], ![24, -22, 47, 1], ![38, -34, 40, 2], ![25, -35, 41, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -25, 46, 1], ![126, 0, 0, 42], ![24, -37, 40, 1], ![19, -30, 44, 1],
          ![34, -36, 40, 1], ![20, -18, 49, 1], ![44, -4, 48, 4], ![24, -30, 44, 1],
          ![15, -16, 50, 1], ![42, -44, 34, 2], ![29, -42, 37, 1], ![33, -33, 42, 1],
          ![57, -63, 12, 3], ![30, -45, 35, 1], ![18, -30, 44, 2], ![19, -31, 44, 1],
          ![17, -27, 46, 1], ![26, -46, 34, 2], ![14, -25, 47, 1], ![27, -33, 42, 3],
          ![19, -25, 47, 1], ![24, -35, 42, 1], ![28, -30, 44, 2], ![39, -11, 49, 1],
          ![23, -37, 41, 1], ![16, -20, 48, 4], ![24, -25, 47, 1], ![16, -28, 46, 1],
          ![14, -12, 52, 1], ![16, -26, 47, 1], ![18, -18, 48, 6], ![25, -45, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -22, 46, 1], ![34, -34, 42, 2], ![30, -45, 36, 1], ![129, 0, 0, 43],
          ![26, -36, 42, 1], ![54, -39, 36, 3], ![24, -16, 48, 8], ![13, 13, 52, 13],
          ![25, -21, 49, 1], ![28, -42, 38, 2], ![26, -47, 35, 1], ![21, -27, 47, 1],
          ![25, -33, 44, 1], ![26, -33, 44, 1], ![38, -30, 44, 2], ![15, -23, 49, 1],
          ![39, -39, 39, 3], ![46, -46, 34, 2], ![26, -27, 47, 1], ![18, -30, 46, 1],
          ![20, -30, 46, 1], ![52, -32, 41, 1], ![16, -20, 50, 2], ![18, -24, 48, 3],
          ![19, -21, 50, 1], ![12, -12, 52, 4], ![16, -24, 49, 1], ![51, -41, 37, 1],
          ![70, 0, 42, 7], ![38, -43, 38, 1], ![36, -32, 44, 2], ![16, -22, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -20, 50, 1], ![22, -34, 44, 2], ![0, 12, 57, 3], ![14, -10, 54, 1],
          ![21, -22, 50, 1], ![15, -20, 51, 1], ![132, 0, 0, 44], ![35, -41, 40, 1],
          ![23, -16, 52, 1], ![108, -54, -18, 18], ![20, -20, 51, 1], ![29, -21, 50, 1],
          ![18, -32, 46, 1], ![39, -20, 49, 1], ![22, -16, 52, 2], ![26, -48, 36, 1],
          ![20, -36, 44, 1], ![30, -26, 48, 2], ![20, -26, 49, 1], ![27, -32, 46, 1],
          ![33, -57, 27, 3], ![31, -44, 39, 1], ![28, -42, 40, 2], ![29, -36, 44, 1],
          ![23, -18, 52, 1], ![40, -48, 32, 8], ![17, -22, 51, 1], ![27, -33, 45, 3],
          ![23, -35, 45, 1], ![36, -44, 39, 1], ![26, -36, 44, 2], ![14, -20, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -48, 36, 1], ![30, -16, 52, 2], ![28, -31, 47, 1], ![21, -21, 49, 7],
          ![28, -18, 52, 1], ![19, -32, 47, 1], ![48, -12, 48, 12], ![6, -8, 56, 1],
          ![23, -41, 42, 1], ![30, -40, 42, 2], ![24, -36, 45, 1], ![19, -26, 50, 1],
          ![21, -38, 44, 1], ![12, 0, 57, 3], ![20, -20, 52, 2], ![25, -43, 41, 1],
          ![35, -33, 46, 1], ![18, -30, 48, 2], ![18, -33, 47, 1], ![14, -22, 52, 1],
          ![23, -33, 47, 1], ![16, -27, 50, 1], ![32, -24, 50, 2], ![24, -42, 42, 1],
          ![45, -24, 48, 3], ![44, -24, 48, 4], ![18, -25, 51, 1], ![33, -25, 50, 1],
          ![42, -32, 46, 1], ![30, -35, 46, 1], ![52, -32, 44, 2], ![24, -30, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -37, 45, 1], ![38, -44, 40, 2], ![10, -15, 55, 1], ![33, -35, 46, 1],
          ![33, -33, 47, 1], ![35, -28, 49, 1], ![36, -28, 48, 4], ![25, -46, 40, 1],
          ![35, -35, 46, 1], ![32, -48, 38, 2], ![36, -45, 36, 9], ![11, -19, 54, 1],
          ![19, -31, 49, 1], ![16, -19, 54, 1], ![138, 0, 0, 46], ![41, -17, 52, 1],
          ![17, -27, 51, 1], ![36, -48, 36, 6], ![34, -27, 50, 1], ![27, -37, 46, 1],
          ![11, -17, 55, 1], ![14, -17, 55, 1], ![54, -64, 22, 2], ![29, -31, 49, 1],
          ![35, -45, 41, 1], ![40, -44, 40, 4], ![36, -48, 39, 1], ![27, -27, 51, 1],
          ![39, -30, 48, 3], ![20, -28, 51, 1], ![14, 14, 56, 14], ![16, -26, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -26, 52, 1], ![50, -10, 52, 2], ![114, -57, -19, 19], ![15, -9, 57, 3],
          ![28, -30, 50, 1], ![28, -40, 45, 1], ![48, -24, 48, 8], ![39, -47, 40, 1],
          ![30, -30, 50, 1], ![34, -44, 42, 2], ![24, -37, 47, 1], ![25, -31, 50, 1],
          ![19, -27, 52, 1], ![50, -45, 40, 1], ![6, 18, 60, 6], ![29, -37, 47, 1],
          ![33, -15, 55, 1], ![30, -30, 50, 2], ![15, -20, 55, 1], ![141, 0, 0, 47],
          ![21, -32, 50, 1], ![48, -36, 45, 3], ![16, -22, 54, 2], ![18, -28, 52, 1],
          ![39, -45, 42, 1], ![52, -12, 52, 4], ![25, -30, 51, 1], ![23, -40, 46, 1],
          ![25, -40, 46, 1], ![36, -37, 47, 1], ![56, -36, 44, 2], ![19, -21, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -45, 42, 3], ![22, -36, 48, 2], ![26, -23, 54, 1], ![28, -28, 52, 1],
          ![21, -24, 54, 1], ![56, -21, 49, 7], ![44, -52, 36, 4], ![39, -60, 30, 3],
          ![29, -47, 42, 1], ![30, -32, 50, 2], ![33, -30, 51, 1], ![31, -44, 44, 1],
          ![26, -24, 54, 1], ![34, -47, 42, 1], ![42, -42, 44, 2], ![33, -28, 52, 1],
          ![19, -30, 52, 1], ![70, -42, 38, 2], ![27, -30, 51, 3], ![20, -20, 56, 1],
          ![24, -30, 52, 1], ![24, -40, 47, 1], ![40, -52, 38, 2], ![55, -33, 44, 11],
          ![19, -26, 54, 1], ![144, 0, 0, 48], ![48, -40, 45, 1], ![27, -42, 46, 1],
          ![21, -33, 51, 1], ![35, -20, 55, 1], ![22, -38, 48, 2], ![23, -31, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![43, -40, 46, 1], ![26, -30, 52, 2], ![28, -35, 50, 1], ![28, -20, 56, 1],
          ![39, -36, 48, 3], ![26, -41, 47, 1], ![52, -40, 44, 4], ![15, -25, 55, 1],
          ![34, -30, 52, 1], ![48, -52, 38, 2], ![26, -43, 46, 1], ![27, -18, 54, 9],
          ![25, -36, 50, 1], ![25, -38, 49, 1], ![46, -60, 32, 2], ![26, -32, 52, 1],
          ![20, -28, 54, 1], ![46, -50, 40, 2], ![52, -13, 52, 13], ![27, -22, 56, 1],
          ![29, -32, 52, 1], ![20, -26, 55, 1], ![48, -60, 30, 6], ![26, -28, 54, 1],
          ![21, -37, 50, 1], ![60, -52, 36, 4], ![24, -26, 55, 1], ![21, -21, 57, 1],
          ![14, -12, 60, 1], ![30, -39, 48, 3], ![28, -40, 48, 2], ![30, -28, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![147, 0, 0, 49], ![42, -34, 50, 2], ![29, -46, 45, 1], ![23, -43, 47, 1],
          ![15, -25, 56, 1], ![18, -25, 56, 1], ![56, -48, 40, 4], ![31, -23, 56, 1],
          ![45, -48, 42, 3], ![30, -16, 58, 2], ![24, -40, 49, 1], ![33, -43, 47, 1],
          ![24, -30, 54, 1], ![41, -38, 49, 1], ![38, -40, 48, 2], ![39, -33, 51, 3],
          ![33, -45, 46, 1], ![60, -32, 48, 2], ![36, -51, 42, 1], ![35, -45, 46, 1],
          ![23, -37, 51, 1], ![20, -31, 54, 1], ![18, -20, 58, 2], ![27, -37, 51, 1],
          ![31, -53, 41, 1], ![32, -32, 52, 4], ![39, -54, 39, 3], ![11, -19, 59, 1],
          ![17, -27, 56, 1], ![16, -19, 59, 1], ![30, -42, 48, 2], ![52, -42, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -31, 54, 1], ![30, -6, 60, 6], ![21, -38, 51, 1], ![19, -25, 57, 1],
          ![26, -36, 52, 1], ![20, -30, 55, 1], ![80, 0, 48, 8], ![21, -21, 56, 7],
          ![16, -28, 56, 1], ![60, -50, 40, 2], ![25, -30, 55, 1], ![31, -36, 52, 1],
          ![45, -54, 36, 9], ![16, -26, 57, 1], ![22, -36, 52, 2], ![21, -37, 52, 1],
          ![21, -33, 54, 1], ![10, -10, 62, 2], ![20, -31, 55, 1], ![57, -48, 42, 3],
          ![19, -21, 59, 1], ![24, -31, 55, 1], ![30, -40, 50, 2], ![30, -56, 40, 1],
          ![55, -11, 55, 11], ![36, -24, 56, 4], ![33, -46, 47, 1], ![31, -28, 56, 1],
          ![21, -27, 57, 1], ![45, -26, 55, 1], ![24, -12, 60, 6], ![35, -55, 41, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -40, 50, 1], ![38, -50, 44, 2], ![24, -32, 55, 1], ![35, -48, 46, 1],
          ![24, -42, 50, 1], ![33, -24, 57, 3], ![40, -24, 56, 4], ![29, -42, 50, 1],
          ![31, -47, 47, 1], ![40, -40, 50, 2], ![23, -28, 57, 1], ![19, -35, 54, 1],
          ![28, -30, 56, 1], ![24, -35, 54, 1], ![58, -34, 50, 2], ![15, -21, 60, 1],
          ![153, 0, 0, 51], ![16, -20, 60, 2], ![16, -24, 59, 1], ![29, -35, 54, 1],
          ![49, -50, 44, 1], ![36, -44, 49, 1], ![32, -34, 54, 2], ![27, -18, 60, 3],
          ![39, -31, 55, 1], ![24, -24, 56, 8], ![36, -32, 55, 1], ![24, -36, 54, 1],
          ![18, -32, 56, 1], ![14, -25, 59, 1], ![30, -46, 48, 2], ![19, -25, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -50, 46, 1], ![38, -42, 50, 2], ![126, -63, -21, 21], ![27, -32, 56, 1],
          ![18, -28, 58, 1], ![24, -25, 59, 1], ![56, -68, 28, 4], ![39, -27, 57, 1],
          ![23, -28, 58, 1], ![6, 12, 66, 6], ![20, -33, 56, 1], ![25, -35, 55, 1],
          ![23, -41, 52, 1], ![26, -41, 52, 1], ![30, -40, 52, 2], ![23, -31, 57, 1],
          ![25, -43, 51, 1], ![42, -46, 48, 2], ![30, -35, 55, 1], ![49, -47, 47, 1],
          ![33, -51, 45, 3], ![30, -33, 56, 1], ![32, -44, 50, 2], ![21, -38, 54, 1],
          ![33, -35, 55, 1], ![156, 0, 0, 52], ![19, -32, 57, 1], ![12, 0, 66, 3],
          ![24, -42, 52, 1], ![24, -32, 57, 1], ![18, -24, 60, 2], ![29, -42, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -38, 54, 1], ![32, -48, 48, 2], ![16, -28, 59, 1], ![28, -52, 46, 1],
          ![15, -23, 61, 1], ![38, -35, 55, 1], ![60, -36, 48, 12], ![23, -35, 56, 1],
          ![15, -26, 60, 1], ![56, -14, 56, 14], ![35, -36, 55, 1], ![49, -45, 49, 1],
          ![23, -43, 52, 1], ![54, -27, 54, 9], ![42, -54, 44, 2], ![31, -37, 55, 1],
          ![43, -32, 56, 1], ![42, -48, 48, 2], ![28, -45, 51, 1], ![21, -21, 62, 1],
          ![33, -43, 52, 1], ![34, -37, 55, 1], ![58, -60, 38, 2], ![21, -27, 60, 1],
          ![33, -57, 42, 3], ![20, -24, 60, 4], ![36, -37, 55, 1], ![15, -25, 61, 1],
          ![34, -56, 44, 1], ![34, -47, 50, 1], ![22, -14, 64, 2], ![12, -6, 66, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -49, 49, 1], ![46, -60, 40, 2], ![48, -41, 52, 1], ![159, 0, 0, 53],
          ![19, -35, 57, 1], ![18, -23, 62, 1], ![16, 16, 64, 16], ![27, -37, 56, 1],
          ![23, -33, 58, 1], ![52, -54, 44, 2], ![30, -33, 57, 3], ![23, -23, 62, 1],
          ![29, -35, 57, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Witnesses :
    Fin 36 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block035Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036_checked :
    ∀ b : Fin 36,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Block035_checked

/-- The checked finite certificate for representative 036. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative036_checked

/-- Escalation code for representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 3, 10)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 0, 1], ![6, 0, 0, 2], ![4, -1, 2, 1], ![9, 0, 0, 3], ![3, -2, 3, 1],
          ![2, -1, 4, 1], ![12, 0, 0, 4], ![3, -3, 4, 1], ![4, -5, 3, 1], ![8, -2, 4, 2],
          ![9, -5, 3, 1], ![12, -2, 3, 1], ![9, -2, 5, 1], ![5, -5, 5, 1], ![18, 0, 0, 6],
          ![3, -2, 7, 1], ![10, -5, 5, 1], ![6, -4, 6, 2], ![2, -1, 8, 1], ![21, 0, 0, 7],
          ![7, -9, 4, 1], ![12, -3, 6, 3], ![4, -2, 8, 2], ![8, -10, 4, 1],
          ![8, -4, 8, 1], ![24, 0, 0, 8], ![4, 3, 10, 1], ![5, -4, 9, 1], ![7, -4, 9, 1],
          ![5, -5, 9, 1], ![6, -6, 8, 2], ![12, -6, 8, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, 0, 0, 9], ![8, -10, 6, 2], ![8, -13, 4, 1], ![0, 4, 12, 1], ![9, -9, 8, 1],
          ![10, -5, 10, 1], ![16, -4, 8, 4], ![9, -6, 9, 3], ![4, -5, 11, 1],
          ![18, -10, 6, 2], ![9, -5, 11, 1], ![12, -9, 9, 1], ![5, -4, 12, 1],
          ![7, 3, 13, 1], ![24, -4, 6, 2], ![10, -4, 12, 1], ![33, 0, 0, 11],
          ![18, -4, 10, 2], ![6, -3, 12, 3], ![10, -6, 12, 1], ![7, -7, 12, 1],
          ![17, -17, 3, 1], ![10, -10, 10, 2], ![3, -3, 14, 1], ![7, -6, 13, 1],
          ![36, 0, 0, 12], ![13, -13, 9, 1], ![8, -7, 13, 1], ![5, -5, 14, 1],
          ![8, -5, 14, 1], ![6, -4, 14, 2], ![7, -6, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -2, 15, 1], ![20, -10, 10, 2], ![9, -9, 13, 1], ![39, 0, 0, 13],
          ![9, -9, 12, 3], ![13, -9, 13, 1], ![12, -8, 12, 4], ![15, -11, 12, 1],
          ![9, -6, 15, 1], ![4, -2, 16, 2], ![10, -9, 14, 1], ![12, -15, 9, 3],
          ![21, -22, 0, 1], ![15, -5, 15, 1], ![42, 0, 0, 14], ![12, -12, 13, 1],
          ![10, -14, 12, 1], ![14, -18, 8, 2], ![22, -17, 8, 1], ![15, -14, 12, 1],
          ![12, -2, 17, 1], ![16, -17, 10, 1], ![24, -6, 12, 6], ![5, -6, 17, 1],
          ![13, -10, 15, 1], ![8, -4, 16, 4], ![8, -13, 14, 1], ![8, -7, 17, 1],
          ![13, -13, 14, 1], ![27, -15, 9, 3], ![16, -20, 8, 2], ![10, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -14, 14, 1], ![16, -8, 16, 2], ![7, -9, 17, 1], ![10, -9, 17, 1],
          ![7, -7, 18, 1], ![18, -17, 12, 1], ![48, 0, 0, 16], ![15, -15, 14, 1],
          ![36, -6, 9, 3], ![8, 6, 20, 2], ![20, -25, 4, 1], ![10, -11, 17, 1],
          ![9, -9, 18, 1], ![13, -5, 19, 1], ![10, -8, 18, 2], ![27, -6, 15, 3],
          ![9, -10, 18, 1], ![14, -8, 18, 2], ![8, -5, 20, 1], ![51, 0, 0, 17],
          ![7, -11, 18, 1], ![28, -7, 14, 7], ![10, -10, 18, 2], ![13, -5, 20, 1],
          ![12, -9, 19, 1], ![12, -12, 16, 4], ![15, -15, 15, 3], ![13, -12, 18, 1],
          ![17, -11, 18, 1], ![9, -5, 21, 1], ![24, -12, 16, 2], ![15, -10, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -11, 19, 1], ![54, 0, 0, 18], ![21, -17, 15, 1], ![9, -14, 18, 1],
          ![8, -10, 20, 1], ![24, -21, 12, 1], ![16, -20, 12, 4], ![15, -16, 17, 1],
          ![8, -13, 19, 1], ![16, -26, 8, 2], ![13, -13, 19, 1], ![12, -17, 17, 1],
          ![9, -6, 21, 3], ![19, -5, 21, 1], ![0, 8, 24, 2], ![9, -10, 21, 1],
          ![57, 0, 0, 19], ![18, -18, 16, 2], ![2, -1, 24, 1], ![30, -15, 15, 3],
          ![19, -11, 20, 1], ![12, -17, 18, 1], ![20, -10, 20, 2], ![3, -3, 24, 1],
          ![12, -19, 17, 1], ![32, -8, 16, 8], ![18, -17, 18, 1], ![7, -4, 24, 1],
          ![15, -9, 22, 1], ![9, 3, 25, 1], ![18, -12, 18, 6], ![9, -11, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -4, 24, 1], ![8, -10, 22, 2], ![9, -9, 23, 1], ![24, -12, 20, 1],
          ![8, -12, 22, 1], ![6, -3, 24, 3], ![36, -20, 12, 4], ![19, -19, 18, 1],
          ![24, -25, 13, 1], ![18, -10, 22, 2], ![5, -5, 25, 1], ![14, -15, 21, 1],
          ![27, -17, 18, 1], ![16, -17, 20, 1], ![24, -18, 18, 2], ![10, -14, 22, 1],
          ![63, 0, 0, 21], ![10, -8, 24, 2], ![15, -25, 15, 1], ![10, -10, 24, 1],
          ![13, -20, 19, 1], ![19, -1, 25, 1], ![14, 6, 26, 2], ![21, -27, 12, 3],
          ![13, -22, 18, 1], ![48, -8, 12, 4], ![24, -17, 20, 1], ![9, -14, 23, 1],
          ![7, -2, 27, 1], ![17, -21, 19, 1], ![20, -8, 24, 2], ![8, -10, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 25, 1], ![66, 0, 0, 22], ![36, -9, 18, 9], ![14, -15, 23, 1],
          ![13, -13, 24, 1], ![2, -1, 28, 1], ![36, -8, 20, 4], ![15, -21, 20, 1],
          ![10, -14, 24, 1], ![12, -6, 24, 6], ![18, -13, 24, 1], ![14, -20, 21, 1],
          ![17, -16, 23, 1], ![22, -17, 22, 1], ![20, -12, 24, 2], ![13, -15, 24, 1],
          ![12, -7, 27, 1], ![14, -14, 24, 2], ![17, -17, 23, 1], ![69, 0, 0, 23],
          ![24, -30, 12, 3], ![7, -9, 27, 1], ![34, -34, 6, 2], ![21, -14, 21, 7],
          ![12, -9, 27, 1], ![20, -20, 20, 4], ![14, -5, 28, 1], ![24, -12, 24, 3],
          ![22, -4, 27, 1], ![39, -5, 21, 1], ![6, -6, 28, 2], ![15, -21, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -11, 27, 1], ![14, -12, 26, 2], ![23, -25, 19, 1], ![14, -16, 25, 1],
          ![14, -20, 23, 1], ![25, -25, 19, 1], ![72, 0, 0, 24], ![13, -12, 27, 1],
          ![17, -22, 22, 1], ![26, -26, 18, 2], ![20, -25, 20, 1], ![12, -21, 23, 1],
          ![17, -19, 24, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Witnesses :
    Fin 8 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block007Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037_checked :
    ∀ b : Fin 8,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Block007_checked

/-- The checked finite certificate for representative 037. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative037_checked

/-- Escalation code for representative 038. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 3, 11)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 038. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 0, 1], ![6, 0, 0, 2], ![4, 1, 2, 1], ![9, 0, 0, 3], ![5, -5, 0, 1],
          ![6, -2, 3, 1], ![12, 0, 0, 4], ![9, -4, 2, 1], ![7, -2, 4, 1], ![8, 2, 4, 2],
          ![6, -2, 5, 1], ![3, -1, 6, 1], ![6, 0, 6, 1], ![2, 2, 7, 1], ![18, 0, 0, 6],
          ![5, -4, 6, 1], ![7, -4, 6, 1], ![10, -10, 0, 2], ![6, -7, 5, 1],
          ![21, 0, 0, 7], ![4, -2, 8, 1], ![12, 3, 6, 3], ![12, -4, 6, 2], ![5, -4, 8, 1],
          ![7, -4, 8, 1], ![24, 0, 0, 8], ![4, -3, 9, 1], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 038. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Block000_checked

/-- The checked finite certificate for representative 038. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative038_checked

/-- Escalation code for representative 039. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 3, 12)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 039. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 0, 1], ![6, 0, 0, 2], ![2, -1, 2, 1], ![9, 0, 0, 3], ![4, -1, 3, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 039. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Block000_checked

/-- The checked finite certificate for representative 039. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative039_checked

/-- Escalation code for representative 040. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 2)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 040. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 2, 1], ![4, 0, 4, 2], ![6, -3, 1, 1], ![6, 0, 6, 3], ![3, 0, 5, 1],
          ![7, -5, 2, 1], ![8, 0, 8, 4], ![8, -6, 2, 1], ![5, -4, 5, 1], ![12, -6, 2, 2],
          ![2, 5, 7, 1], ![1, 2, 8, 1], ![2, 0, 8, 1], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 040. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Block000_checked

/-- The checked finite certificate for representative 040. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative040_checked

/-- Escalation code for representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 3)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 1, 1], ![4, -2, 2, 2], ![3, -3, 2, 1], ![6, -3, 3, 3], ![2, 1, 5, 1],
          ![5, 0, 5, 1], ![8, -4, 4, 4], ![2, -1, 6, 1], ![6, -5, 4, 1], ![6, -6, 4, 2],
          ![5, -5, 5, 1], ![8, -5, 5, 1], ![2, 2, 8, 1], ![9, -8, 3, 1], ![12, -6, 6, 6],
          ![7, -6, 6, 1], ![4, -3, 8, 1], ![4, 2, 10, 2], ![5, -6, 7, 1], ![14, -7, 7, 7],
          ![4, -3, 9, 1], ![9, -9, 6, 3], ![10, 0, 10, 2], ![10, -12, 2, 1],
          ![6, -5, 9, 1], ![16, -8, 8, 8], ![5, -6, 9, 1], ![7, -8, 8, 1], ![9, -8, 8, 1],
          ![7, -11, 6, 1], ![4, -2, 12, 2], ![7, -6, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -9, 9, 9], ![12, -10, 8, 2], ![13, -9, 8, 1], ![12, -6, 10, 1], ![4, 1, 13, 1],
          ![10, -12, 7, 1], ![12, -12, 8, 4], ![6, 3, 15, 3], ![0, 4, 14, 1],
          ![10, -10, 10, 2], ![9, -11, 9, 1], ![8, -10, 10, 1], ![10, -10, 10, 1],
          ![5, -5, 13, 1], ![16, -10, 10, 2], ![4, -3, 14, 1], ![22, -11, 11, 11],
          ![4, 4, 16, 2], ![15, 0, 15, 3], ![8, -9, 12, 1], ![6, -5, 14, 1],
          ![19, -11, 9, 1], ![18, -16, 6, 2], ![8, -13, 10, 1], ![9, -6, 14, 1],
          ![24, -12, 12, 12], ![9, -9, 13, 1], ![10, -11, 12, 1], ![8, -5, 15, 1],
          ![8, -10, 13, 1], ![14, -12, 12, 2], ![10, -12, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -8, 14, 1], ![8, -6, 16, 2], ![12, -6, 15, 1], ![26, -13, 13, 13],
          ![6, -3, 18, 3], ![3, -3, 17, 1], ![8, 4, 20, 4], ![8, -3, 17, 1],
          ![9, -14, 12, 1], ![10, -12, 14, 2], ![9, -13, 13, 1], ![18, -15, 12, 3],
          ![14, -11, 14, 1], ![5, -6, 17, 1], ![28, -14, 14, 14], ![18, -14, 12, 1],
          ![4, -4, 18, 1], ![8, -6, 18, 2], ![6, 0, 19, 1], ![15, -20, 8, 1],
          ![10, -15, 13, 1], ![13, -15, 13, 1], ![18, -18, 12, 6], ![13, -4, 18, 1],
          ![8, -9, 17, 1], ![20, 0, 20, 4], ![15, -17, 12, 1], ![2, -1, 20, 1],
          ![6, -5, 19, 1], ![15, -15, 15, 3], ![20, -24, 4, 2], ![16, -15, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -8, 18, 1], ![12, -10, 18, 2], ![24, -14, 13, 1], ![10, -15, 15, 1],
          ![14, -11, 17, 1], ![10, -12, 17, 1], ![32, -16, 16, 16], ![17, -8, 18, 1],
          ![24, -15, 15, 3], ![10, -12, 18, 2], ![25, -17, 12, 1], ![19, -8, 18, 1],
          ![14, -19, 13, 1], ![17, -16, 15, 1], ![14, -16, 16, 2], ![6, 6, 24, 3],
          ![8, -8, 20, 1], ![18, -16, 16, 2], ![13, -20, 13, 1], ![34, -17, 17, 17],
          ![12, -13, 18, 1], ![21, -21, 14, 7], ![14, -22, 12, 2], ![22, -18, 14, 1],
          ![9, -14, 18, 1], ![8, -4, 24, 4], ![27, -24, 9, 3], ![13, -10, 20, 1],
          ![17, -20, 14, 1], ![17, -9, 20, 1], ![14, -12, 20, 2], ![14, -13, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -17, 17, 1], ![36, -18, 18, 18], ![15, -17, 17, 1], ![20, -9, 20, 1],
          ![18, -15, 18, 1], ![18, -20, 15, 1], ![24, -20, 16, 4], ![10, -5, 23, 1],
          ![12, -15, 19, 1], ![26, -18, 16, 2], ![14, -4, 23, 1], ![16, -15, 19, 1],
          ![21, -18, 18, 3], ![10, -16, 19, 1], ![24, -12, 20, 2], ![15, -14, 20, 1],
          ![38, -19, 19, 19], ![8, 2, 26, 2], ![9, -11, 22, 1], ![12, -9, 24, 3],
          ![8, -9, 23, 1], ![14, -8, 23, 1], ![20, -24, 14, 2], ![10, -12, 22, 1],
          ![12, -16, 20, 1], ![24, -24, 16, 8], ![12, -18, 19, 1], ![7, -8, 24, 1],
          ![8, -13, 22, 1], ![17, -18, 19, 1], ![12, 6, 30, 6], ![18, -9, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -21, 17, 1], ![0, 8, 28, 2], ![13, -5, 25, 1], ![13, -14, 22, 1],
          ![7, -10, 24, 1], ![15, -18, 21, 3], ![20, -20, 20, 4], ![15, -26, 14, 1],
          ![23, -20, 18, 1], ![18, -22, 18, 2], ![17, -20, 19, 1], ![12, -19, 20, 1],
          ![7, -6, 26, 1], ![9, -14, 23, 1], ![16, -20, 20, 2], ![14, -16, 22, 1],
          ![42, -21, 21, 21], ![20, -20, 20, 2], ![15, -9, 25, 1], ![10, -15, 23, 1],
          ![10, -17, 22, 1], ![7, -11, 25, 1], ![10, -10, 26, 2], ![12, -9, 27, 3],
          ![20, -20, 20, 1], ![32, -20, 20, 4], ![17, -13, 24, 1], ![13, -18, 22, 1],
          ![20, -17, 22, 1], ![17, -11, 25, 1], ![8, -6, 28, 2], ![18, -18, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -13, 25, 1], ![44, -22, 22, 22], ![27, -27, 18, 9], ![16, -15, 24, 1],
          ![12, -11, 26, 1], ![13, -8, 27, 1], ![8, 8, 32, 4], ![14, -16, 24, 1],
          ![15, -16, 24, 1], ![30, 0, 30, 6], ![17, -18, 23, 1], ![18, -23, 20, 1],
          ![10, -15, 25, 1], ![13, -15, 25, 1], ![16, -18, 24, 2], ![9, -8, 28, 1],
          ![10, -11, 27, 1], ![12, -10, 28, 2], ![23, -13, 25, 1], ![46, -23, 23, 23],
          ![30, -36, 6, 3], ![13, -20, 23, 1], ![38, -22, 18, 2], ![14, 7, 35, 7],
          ![8, -10, 28, 1], ![36, -32, 12, 4], ![15, -25, 20, 1], ![18, -15, 27, 3],
          ![24, -21, 22, 1], ![9, -8, 29, 1], ![16, -26, 20, 2], ![8, -5, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -16, 26, 1], ![18, -12, 28, 2], ![13, -14, 27, 1], ![16, -20, 24, 1],
          ![17, -20, 24, 1], ![25, -5, 28, 1], ![48, -24, 24, 24], ![12, -19, 25, 1],
          ![8, 6, 32, 1], ![18, -18, 26, 2], ![15, -21, 24, 1], ![14, -13, 28, 1],
          ![10, -11, 29, 1], ![15, -18, 27, 3], ![20, -22, 24, 2], ![14, -11, 29, 1],
          ![13, -14, 28, 1], ![16, -10, 30, 2], ![18, -20, 25, 1], ![22, -23, 23, 1],
          ![10, -17, 27, 1], ![14, -24, 23, 1], ![16, -20, 26, 2], ![19, -14, 28, 1],
          ![21, -24, 24, 3], ![28, -24, 24, 4], ![7, -11, 30, 1], ![18, -15, 28, 1],
          ![12, -11, 30, 1], ![17, -13, 29, 1], ![20, -24, 24, 2], ![27, -24, 24, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -23, 24, 1], ![24, -16, 28, 2], ![17, -11, 30, 1], ![14, -19, 27, 1],
          ![12, -21, 26, 1], ![7, -3, 33, 1], ![16, -12, 32, 4], ![16, -15, 29, 1],
          ![20, -31, 19, 1], ![24, -12, 30, 2], ![21, -33, 18, 3], ![16, -25, 24, 1],
          ![10, -14, 30, 1], ![38, -20, 23, 1], ![52, -26, 26, 26], ![15, -14, 30, 1],
          ![22, -25, 24, 1], ![12, -6, 36, 6], ![35, 0, 35, 7], ![14, -9, 32, 1],
          ![15, -26, 24, 1], ![15, -15, 30, 1], ![6, -6, 34, 2], ![20, -21, 27, 1],
          ![24, -18, 28, 1], ![16, 8, 40, 8], ![17, -28, 23, 1], ![20, -25, 25, 1],
          ![21, -18, 30, 3], ![22, -28, 23, 1], ![16, -6, 34, 2], ![10, -12, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![5, -6, 34, 1], ![18, -28, 24, 2], ![33, -33, 22, 11], ![54, -27, 27, 27],
          ![18, -29, 23, 1], ![30, -24, 25, 1], ![20, -24, 28, 4], ![17, -28, 24, 1],
          ![13, -18, 30, 1], ![18, -26, 26, 2], ![17, -20, 29, 1], ![9, -14, 32, 1],
          ![18, -18, 30, 1], ![18, -24, 27, 1], ![36, -30, 24, 6], ![12, -19, 30, 1],
          ![14, -21, 29, 1], ![28, -22, 28, 2], ![17, -19, 30, 1], ![20, -34, 20, 1],
          ![7, -10, 34, 1], ![39, -27, 24, 3], ![10, -12, 34, 2], ![13, -20, 30, 1],
          ![15, -20, 30, 1], ![56, -28, 28, 28], ![9, -11, 34, 1], ![15, -16, 32, 1],
          ![18, -24, 28, 1], ![13, -14, 33, 1], ![36, -28, 24, 2], ![12, -21, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -18, 30, 3], ![8, -8, 36, 2], ![17, -23, 29, 1], ![24, -24, 28, 1],
          ![27, -30, 24, 1], ![15, -15, 33, 1], ![16, -12, 36, 4], ![12, 3, 39, 3],
          ![13, -18, 32, 1], ![12, 0, 38, 2], ![23, -25, 28, 1], ![28, -24, 28, 1],
          ![18, -18, 32, 1], ![25, -25, 28, 1], ![30, -40, 16, 2], ![12, -21, 31, 1],
          ![58, -29, 29, 29], ![20, -30, 26, 2], ![30, -36, 21, 3], ![16, -25, 29, 1],
          ![12, -15, 34, 1], ![29, -23, 29, 1], ![26, -30, 26, 2], ![8, -13, 35, 1],
          ![22, -25, 29, 1], ![36, -36, 24, 12], ![28, -14, 33, 1], ![33, -14, 32, 1],
          ![14, -16, 34, 1], ![29, -14, 33, 1], ![26, -8, 36, 2], ![22, -24, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -21, 32, 1], ![16, -18, 34, 2], ![17, -31, 26, 1], ![20, -16, 34, 1],
          ![18, 9, 45, 9], ![19, -19, 33, 1], ![40, 0, 40, 8], ![28, -29, 27, 1],
          ![27, -24, 30, 1], ![30, -34, 24, 2], ![27, -31, 26, 1], ![0, 12, 42, 3],
          ![30, -36, 22, 1], ![25, -21, 32, 1], ![4, -2, 40, 2], ![19, -18, 34, 1],
          ![24, -29, 28, 1], ![12, -10, 38, 2], ![35, -17, 32, 1], ![18, -23, 32, 1],
          ![14, -7, 42, 7], ![10, -12, 37, 1], ![30, -30, 30, 6], ![30, -25, 30, 1],
          ![24, -18, 34, 1], ![40, -48, 8, 4], ![19, -11, 37, 1], ![16, -20, 34, 1],
          ![18, -24, 32, 1], ![27, -33, 27, 3], ![32, -30, 28, 2], ![27, -18, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![62, -31, 31, 31], ![24, -16, 36, 2], ![9, -14, 37, 1], ![12, -19, 35, 1],
          ![30, -30, 28, 1], ![19, -23, 33, 1], ![24, -20, 36, 4], ![20, -21, 34, 1],
          ![24, -30, 30, 3], ![48, -28, 26, 2], ![35, -21, 32, 1], ![28, -24, 32, 1],
          ![20, -29, 30, 1], ![18, -24, 33, 1], ![20, -30, 30, 2], ![30, -30, 30, 3],
          ![20, -26, 32, 1], ![28, -22, 34, 2], ![14, -16, 37, 1], ![44, -36, 22, 1],
          ![12, -21, 35, 1], ![39, -39, 26, 13], ![20, -24, 34, 2], ![14, -14, 38, 1],
          ![10, -17, 37, 1], ![64, -32, 32, 32], ![15, -15, 39, 3], ![42, -35, 28, 7],
          ![10, -15, 38, 1], ![13, -15, 38, 1], ![34, -16, 36, 2], ![32, -29, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -17, 37, 1], ![48, -30, 30, 6], ![15, -9, 40, 1], ![38, -23, 32, 1],
          ![14, -13, 39, 1], ![17, -9, 40, 1], ![20, -24, 36, 4], ![16, -25, 34, 1],
          ![18, -23, 35, 1], ![50, -34, 24, 2], ![25, -17, 37, 1], ![29, -34, 28, 1],
          ![12, -9, 42, 3], ![19, -29, 32, 1], ![38, -16, 36, 2], ![35, -26, 32, 1],
          ![12, -15, 39, 1], ![28, -38, 26, 2], ![33, -25, 33, 1], ![66, -33, 33, 33],
          ![14, -18, 38, 1], ![22, -24, 35, 1], ![34, -32, 30, 2], ![18, -33, 30, 1],
          ![24, -26, 34, 1], ![28, -32, 32, 4], ![15, -21, 37, 1], ![34, -33, 29, 1],
          ![14, -19, 38, 1], ![19, -21, 37, 1], ![12, 12, 48, 6], ![18, -19, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -3, 43, 1], ![16, -16, 40, 2], ![23, -29, 33, 1], ![10, -15, 40, 1],
          ![13, -20, 38, 1], ![45, 0, 45, 9], ![36, -32, 32, 4], ![18, -20, 38, 1],
          ![23, -4, 42, 1], ![26, -40, 26, 2], ![20, -30, 33, 1], ![12, -16, 40, 1],
          ![32, -35, 29, 1], ![25, -36, 29, 1], ![68, -34, 34, 34], ![17, -16, 40, 1],
          ![24, -27, 36, 3], ![24, -26, 36, 2], ![25, -35, 30, 1], ![30, -21, 37, 1],
          ![29, -28, 34, 1], ![14, -24, 37, 1], ![42, -42, 28, 14], ![18, -15, 42, 3],
          ![34, -29, 33, 1], ![28, -44, 24, 4], ![17, -20, 39, 1], ![17, -30, 34, 1],
          ![22, -36, 30, 1], ![17, -8, 43, 1], ![44, -36, 28, 2], ![14, -23, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -36, 30, 1], ![18, -28, 36, 2], ![57, -33, 27, 3], ![12, -19, 40, 1],
          ![20, -29, 35, 1], ![24, -38, 29, 1], ![16, -8, 48, 8], ![20, -31, 34, 1],
          ![24, -34, 32, 1], ![54, -48, 18, 6], ![29, -38, 29, 1], ![19, -24, 38, 1],
          ![13, -20, 40, 1], ![22, -36, 31, 1], ![26, -20, 40, 2], ![18, -20, 40, 1],
          ![23, -24, 38, 1], ![34, -40, 28, 2], ![25, -26, 37, 1], ![14, -23, 39, 1],
          ![24, -39, 30, 3], ![29, -33, 33, 1], ![34, -18, 40, 2], ![32, -29, 35, 1],
          ![24, -14, 42, 1], ![28, -24, 40, 4], ![9, -14, 43, 1], ![27, -18, 42, 3],
          ![10, -17, 42, 1], ![35, -35, 35, 7], ![28, -26, 38, 2], ![22, -33, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 32, 1], ![20, -34, 34, 2], ![13, -8, 45, 1], ![28, -14, 42, 1],
          ![20, -35, 33, 1], ![23, -35, 33, 1], ![72, -36, 36, 36], ![16, -25, 39, 1],
          ![18, -15, 43, 1], ![30, -34, 34, 2], ![19, -29, 37, 1], ![20, -37, 32, 1],
          ![22, -25, 39, 1], ![27, -27, 39, 3], ![40, -18, 40, 2], ![34, -36, 32, 1],
          ![32, -23, 39, 1], ![36, -30, 36, 2], ![19, -19, 42, 1], ![19, -28, 38, 1],
          ![22, 11, 55, 11], ![39, -23, 38, 1], ![36, -40, 30, 2], ![22, -24, 40, 1],
          ![30, -33, 36, 3], ![48, -40, 32, 8], ![12, -18, 43, 1], ![16, -15, 44, 1],
          ![25, -24, 40, 1], ![20, -34, 35, 1], ![20, -10, 46, 2], ![24, -15, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -24, 40, 1], ![24, -30, 38, 2], ![23, -25, 40, 1], ![74, -37, 37, 37],
          ![24, -31, 37, 1], ![25, -31, 37, 1], ![52, -36, 32, 4], ![30, -24, 40, 1],
          ![20, -16, 44, 1], ![28, -8, 46, 2], ![24, -30, 39, 3], ![28, -25, 40, 1],
          ![23, -30, 38, 1], ![59, -33, 29, 1], ![32, -30, 38, 2], ![22, -41, 31, 1],
          ![12, -18, 44, 1], ![42, -36, 36, 6], ![13, -23, 42, 1], ![17, -18, 44, 1],
          ![18, -23, 42, 1], ![29, -28, 39, 1], ![20, -32, 38, 2], ![30, -30, 38, 1],
          ![56, -35, 35, 7], ![48, -24, 40, 4], ![23, -33, 37, 1], ![43, -20, 40, 1],
          ![30, -36, 36, 3], ![17, -30, 39, 1], ![30, -28, 40, 2], ![50, -29, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -28, 40, 1], ![76, -38, 38, 38], ![22, -16, 45, 1], ![36, -24, 42, 3],
          ![17, -20, 44, 1], ![10, -12, 47, 1], ![16, 4, 52, 4], ![14, -8, 48, 1],
          ![14, -23, 43, 1], ![18, -22, 44, 2], ![33, -33, 37, 1], ![14, -21, 44, 1],
          ![8, -13, 47, 1], ![25, -29, 40, 1], ![24, -18, 48, 6], ![12, -19, 45, 1],
          ![20, -21, 44, 1], ![16, -18, 46, 2], ![14, -24, 43, 1], ![20, -30, 40, 1],
          ![33, -28, 40, 1], ![36, -18, 45, 3], ![28, -16, 46, 2], ![37, -44, 30, 1],
          ![25, -30, 40, 1], ![40, -48, 28, 4], ![9, -8, 49, 1], ![24, -34, 38, 1],
          ![32, -33, 38, 1], ![33, -38, 35, 1], ![20, -24, 44, 2], ![14, 14, 56, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![78, -39, 39, 39], ![24, -32, 40, 2], ![29, -21, 44, 1], ![32, -20, 44, 1],
          ![24, -33, 39, 1], ![14, -16, 47, 1], ![48, -48, 32, 16], ![18, -9, 54, 9],
          ![24, -23, 44, 1], ![24, -36, 38, 2], ![17, -13, 48, 1], ![23, -28, 42, 1],
          ![10, -17, 47, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Witnesses :
    Fin 20 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block019Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041_checked :
    ∀ b : Fin 20,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Block019_checked

/-- The checked finite certificate for representative 041. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative041_checked

/-- Escalation code for representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 4)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 1, 1], ![6, 0, 2, 2], ![4, -1, 3, 1], ![9, 0, 3, 3], ![3, -2, 4, 1],
          ![2, -1, 5, 1], ![12, 0, 4, 4], ![3, -3, 5, 1], ![4, -5, 4, 1], ![8, -2, 6, 2],
          ![9, -5, 4, 1], ![12, -2, 4, 1], ![9, -2, 6, 1], ![5, -5, 6, 1], ![18, 0, 6, 6],
          ![3, -2, 8, 1], ![10, -5, 6, 1], ![6, -4, 8, 2], ![2, -1, 9, 1], ![21, 0, 7, 7],
          ![7, -9, 5, 1], ![12, -3, 9, 3], ![4, -2, 10, 2], ![8, -10, 5, 1],
          ![8, -4, 9, 1], ![24, 0, 8, 8], ![4, 3, 11, 1], ![5, -4, 10, 1],
          ![7, -4, 10, 1], ![5, -5, 10, 1], ![6, -6, 10, 2], ![12, -6, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, 0, 9, 9], ![8, -10, 8, 2], ![8, -13, 5, 1], ![0, 4, 13, 1], ![9, -9, 9, 1],
          ![10, -5, 11, 1], ![16, -4, 12, 4], ![9, -6, 12, 3], ![4, -5, 12, 1],
          ![18, -10, 8, 2], ![9, -5, 12, 1], ![12, -9, 10, 1], ![5, -4, 13, 1],
          ![7, 3, 14, 1], ![24, -4, 8, 2], ![10, -4, 13, 1], ![33, 0, 11, 11],
          ![18, -4, 12, 2], ![6, -3, 15, 3], ![10, -6, 13, 1], ![7, -7, 13, 1],
          ![17, -17, 4, 1], ![10, -10, 12, 2], ![3, -3, 15, 1], ![7, -6, 14, 1],
          ![36, 0, 12, 12], ![13, -13, 10, 1], ![8, -7, 14, 1], ![5, -5, 15, 1],
          ![8, -5, 15, 1], ![6, -4, 16, 2], ![7, -6, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, -2, 16, 1], ![20, -10, 12, 2], ![9, -9, 14, 1], ![39, 0, 13, 13],
          ![9, -9, 15, 3], ![13, -9, 14, 1], ![12, -8, 16, 4], ![15, -11, 13, 1],
          ![9, -6, 16, 1], ![4, -2, 18, 2], ![10, -9, 15, 1], ![12, -15, 12, 3],
          ![21, -22, 1, 1], ![15, -5, 16, 1], ![42, 0, 14, 14], ![12, -12, 14, 1],
          ![10, -14, 13, 1], ![14, -18, 10, 2], ![22, -17, 9, 1], ![15, -14, 13, 1],
          ![12, -2, 18, 1], ![16, -17, 11, 1], ![24, -6, 18, 6], ![5, -6, 18, 1],
          ![13, -10, 16, 1], ![8, -4, 20, 4], ![8, -13, 15, 1], ![8, -7, 18, 1],
          ![13, -13, 15, 1], ![27, -15, 12, 3], ![16, -20, 10, 2], ![10, -14, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -14, 15, 1], ![16, -8, 18, 2], ![7, -9, 18, 1], ![10, -9, 18, 1],
          ![7, -7, 19, 1], ![18, -17, 13, 1], ![48, 0, 16, 16], ![15, -15, 15, 1],
          ![36, -6, 12, 3], ![8, 6, 22, 2], ![20, -25, 5, 1], ![10, -11, 18, 1],
          ![9, -9, 19, 1], ![13, -5, 20, 1], ![10, -8, 20, 2], ![27, -6, 18, 3],
          ![9, -10, 19, 1], ![14, -8, 20, 2], ![8, -5, 21, 1], ![51, 0, 17, 17],
          ![7, -11, 19, 1], ![28, -7, 21, 7], ![10, -10, 20, 2], ![13, -5, 21, 1],
          ![12, -9, 20, 1], ![12, -12, 20, 4], ![15, -15, 18, 3], ![13, -12, 19, 1],
          ![17, -11, 19, 1], ![9, -5, 22, 1], ![24, -12, 18, 2], ![15, -10, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -11, 20, 1], ![54, 0, 18, 18], ![21, -17, 16, 1], ![9, -14, 19, 1],
          ![8, -10, 21, 1], ![24, -21, 13, 1], ![16, -20, 16, 4], ![15, -16, 18, 1],
          ![8, -13, 20, 1], ![16, -26, 10, 2], ![13, -13, 20, 1], ![12, -17, 18, 1],
          ![9, -6, 24, 3], ![19, -5, 22, 1], ![0, 8, 26, 2], ![9, -10, 22, 1],
          ![57, 0, 19, 19], ![18, -18, 18, 2], ![2, -1, 25, 1], ![30, -15, 18, 3],
          ![19, -11, 21, 1], ![12, -17, 19, 1], ![20, -10, 22, 2], ![3, -3, 25, 1],
          ![12, -19, 18, 1], ![32, -8, 24, 8], ![18, -17, 19, 1], ![7, -4, 25, 1],
          ![15, -9, 23, 1], ![9, 3, 26, 1], ![18, -12, 24, 6], ![9, -11, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -4, 25, 1], ![8, -10, 24, 2], ![9, -9, 24, 1], ![24, -12, 21, 1],
          ![8, -12, 23, 1], ![6, -3, 27, 3], ![36, -20, 16, 4], ![19, -19, 19, 1],
          ![24, -25, 14, 1], ![18, -10, 24, 2], ![5, -5, 26, 1], ![14, -15, 22, 1],
          ![27, -17, 19, 1], ![16, -17, 21, 1], ![24, -18, 20, 2], ![10, -14, 23, 1],
          ![63, 0, 21, 21], ![10, -8, 26, 2], ![15, -25, 16, 1], ![10, -10, 25, 1],
          ![13, -20, 20, 1], ![19, -1, 26, 1], ![14, 6, 28, 2], ![21, -27, 15, 3],
          ![13, -22, 19, 1], ![48, -8, 16, 4], ![24, -17, 21, 1], ![9, -14, 24, 1],
          ![7, -2, 28, 1], ![17, -21, 20, 1], ![20, -8, 26, 2], ![8, -10, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 26, 1], ![66, 0, 22, 22], ![36, -9, 27, 9], ![14, -15, 24, 1],
          ![13, -13, 25, 1], ![2, -1, 29, 1], ![36, -8, 24, 4], ![15, -21, 21, 1],
          ![10, -14, 25, 1], ![12, -6, 30, 6], ![18, -13, 25, 1], ![14, -20, 22, 1],
          ![17, -16, 24, 1], ![22, -17, 23, 1], ![20, -12, 26, 2], ![13, -15, 25, 1],
          ![12, -7, 28, 1], ![14, -14, 26, 2], ![17, -17, 24, 1], ![69, 0, 23, 23],
          ![24, -30, 15, 3], ![7, -9, 28, 1], ![34, -34, 8, 2], ![21, -14, 28, 7],
          ![12, -9, 28, 1], ![20, -20, 24, 4], ![14, -5, 29, 1], ![24, -12, 27, 3],
          ![22, -4, 28, 1], ![39, -5, 22, 1], ![6, -6, 30, 2], ![15, -21, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -11, 28, 1], ![14, -12, 28, 2], ![23, -25, 20, 1], ![14, -16, 26, 1],
          ![14, -20, 24, 1], ![25, -25, 20, 1], ![72, 0, 24, 24], ![13, -12, 28, 1],
          ![17, -22, 23, 1], ![26, -26, 20, 2], ![20, -25, 21, 1], ![12, -21, 24, 1],
          ![17, -19, 25, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Witnesses :
    Fin 8 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block007Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042_checked :
    ∀ b : Fin 8,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Block007_checked

/-- The checked finite certificate for representative 042. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative042_checked

/-- Escalation code for representative 043. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 5)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 043. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 0, 1], ![4, -2, 0, 2], ![3, -1, 3, 1], ![6, -3, 0, 3], ![6, -4, 2, 1],
          ![3, 0, 5, 1], ![8, -4, 0, 4], ![6, -4, 4, 1], ![4, 0, 6, 1], ![6, -2, 6, 2],
          ![7, -4, 5, 1], ![2, -1, 7, 1], ![5, -4, 6, 1], ![7, -6, 5, 1], ![12, -6, 0, 6],
          ![10, -4, 6, 1], ![4, -2, 8, 1], ![12, -8, 4, 2], ![5, -7, 6, 1],
          ![14, -7, 0, 7], ![6, -1, 9, 1], ![9, -3, 9, 3], ![6, 0, 10, 2], ![6, -6, 8, 1],
          ![8, -6, 8, 1], ![16, -8, 0, 8], ![3, -3, 10, 1], ![6, -9, 7, 1],
          ![5, -4, 10, 1], ![11, -9, 7, 1], ![12, -8, 8, 2], ![4, -3, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 043. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -9, 0, 9], ![8, 0, 12, 2], ![7, -4, 11, 1], ![4, -5, 11, 1], ![6, -9, 9, 1],
          ![9, -5, 11, 1], ![12, -4, 12, 4], ![18, -12, 6, 3], ![10, -15, 4, 1],
          ![14, -8, 10, 2], ![6, -2, 13, 1], ![8, -11, 9, 1], ![7, -6, 12, 1],
          ![15, -10, 9, 1], ![4, -2, 14, 2], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 043. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Witnesses :
    Fin 2 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block001Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043_checked :
    ∀ b : Fin 2,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Block001_checked

/-- The checked finite certificate for representative 043. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative043_checked

/-- Escalation code for representative 044. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 6)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 044. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 1, 1], ![4, 0, 2, 2], ![3, 3, 2, 1], ![6, 0, 3, 3], ![8, -2, 2, 1],
          ![2, 1, 5, 1], ![8, 0, 4, 4], ![5, -4, 4, 1], ![3, -3, 5, 1], ![6, 6, 4, 2],
          ![8, -3, 5, 1], ![5, -5, 5, 1], ![5, 0, 7, 1], ![3, 7, 6, 1], ![12, 0, 6, 6],
          ![6, -8, 4, 1], ![6, 1, 8, 1], ![16, -4, 4, 2], ![2, 1, 9, 1], ![14, 0, 7, 7],
          ![6, -4, 8, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 044. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Block000_checked

/-- The checked finite certificate for representative 044. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative044_checked

/-- Escalation code for representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 0, 1], ![4, -2, 0, 2], ![2, 0, 3, 1], ![6, -3, 0, 3], ![5, -4, 2, 1],
          ![9, -4, 1, 1], ![8, -4, 0, 4], ![6, -5, 3, 1], ![8, -3, 4, 1], ![4, 0, 6, 2],
          ![5, -4, 5, 1], ![2, 1, 7, 1], ![6, -3, 6, 1], ![6, -8, 3, 1], ![12, -6, 0, 6],
          ![2, 0, 8, 1], ![2, -1, 8, 1], ![10, -8, 4, 2], ![7, -1, 8, 1], ![14, -7, 0, 7],
          ![11, -6, 6, 1], ![6, 0, 9, 3], ![18, -8, 2, 2], ![10, -8, 6, 1],
          ![3, 0, 10, 1], ![16, -8, 0, 8], ![11, -5, 8, 1], ![12, -5, 8, 1],
          ![18, -8, 4, 1], ![5, 2, 11, 1], ![12, -10, 6, 2], ![10, -8, 8, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -9, 0, 9], ![16, -6, 8, 2], ![12, -10, 7, 1], ![8, -11, 7, 1], ![7, -10, 8, 1],
          ![9, -4, 11, 1], ![8, 0, 12, 4], ![15, -12, 6, 3], ![8, -8, 10, 1],
          ![10, -8, 10, 2], ![6, 0, 13, 1], ![6, -5, 12, 1], ![10, -9, 10, 1],
          ![6, -8, 11, 1], ![4, 2, 14, 2], ![10, -10, 10, 1], ![22, -11, 0, 11],
          ![12, -6, 12, 2], ![27, -12, 3, 3], ![13, -6, 12, 1], ![12, -11, 10, 1],
          ![11, -5, 13, 1], ![12, -16, 6, 2], ![2, -1, 15, 1], ![8, -11, 11, 1],
          ![24, -12, 0, 12], ![6, -8, 13, 1], ![1, 2, 16, 1], ![11, -10, 12, 1],
          ![5, -4, 15, 1], ![4, 0, 16, 2], ![10, -14, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -14, 10, 1], ![4, -2, 16, 2], ![1, 4, 17, 1], ![26, -13, 0, 13],
          ![18, -15, 9, 3], ![7, -11, 13, 1], ![20, -16, 8, 4], ![12, -11, 13, 1],
          ![6, -1, 17, 1], ![14, -2, 16, 2], ![10, -12, 13, 1], ![24, -9, 12, 3],
          ![10, -14, 12, 1], ![5, -4, 17, 1], ![28, -14, 0, 14], ![12, -9, 15, 1],
          ![6, -5, 17, 1], ![22, -12, 12, 2], ![15, -13, 13, 1], ![11, -8, 16, 1],
          ![6, -3, 18, 1], ![9, -9, 16, 1], ![12, 0, 18, 6], ![13, -16, 12, 1],
          ![15, -8, 16, 1], ![36, -16, 4, 4], ![21, -16, 11, 1], ![16, -5, 17, 1],
          ![7, -6, 18, 1], ![15, -12, 15, 3], ![20, -16, 12, 2], ![16, -23, 6, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -9, 17, 1], ![6, 0, 20, 2], ![17, -16, 13, 1], ![10, -17, 13, 1],
          ![10, -8, 18, 1], ![15, -17, 13, 1], ![32, -16, 0, 16], ![12, -21, 10, 1],
          ![6, 3, 21, 3], ![22, -10, 16, 2], ![15, -13, 16, 1], ![9, -14, 16, 1],
          ![11, -10, 18, 1], ![20, -14, 15, 1], ![24, -10, 16, 2], ![18, -9, 18, 3],
          ![16, -20, 12, 1], ![36, -16, 8, 2], ![17, -16, 15, 1], ![34, -17, 0, 17],
          ![10, -12, 18, 1], ![14, 0, 21, 7], ![10, 4, 22, 2], ![13, -16, 16, 1],
          ![15, -12, 18, 1], ![24, -20, 12, 4], ![18, -24, 9, 3], ![10, -9, 20, 1],
          ![18, -16, 16, 1], ![21, -20, 13, 1], ![20, -16, 16, 2], ![10, -10, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -19, 15, 1], ![36, -18, 0, 18], ![10, -8, 21, 1], ![12, -4, 22, 1],
          ![12, -15, 18, 1], ![9, -9, 21, 1], ![32, -12, 16, 4], ![16, -15, 18, 1],
          ![15, -4, 22, 1], ![24, -20, 14, 2], ![18, -20, 15, 1], ![21, -18, 16, 1],
          ![6, 0, 24, 3], ![37, -21, 8, 1], ![16, -22, 14, 2], ![10, -17, 18, 1],
          ![38, -19, 0, 19], ![14, -20, 16, 2], ![19, -9, 21, 1], ![6, -3, 24, 3],
          ![7, -10, 22, 1], ![17, -19, 17, 1], ![18, -8, 22, 2], ![15, -18, 18, 1],
          ![10, -15, 20, 1], ![16, 0, 24, 8], ![11, -11, 22, 1], ![16, -10, 22, 1],
          ![22, -19, 17, 1], ![9, -14, 21, 1], ![30, -24, 12, 6], ![16, -11, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -25, 13, 1], ![16, -16, 20, 2], ![12, -10, 23, 1], ![12, -20, 18, 1],
          ![22, -9, 22, 1], ![21, -3, 24, 3], ![20, -16, 20, 4], ![13, -8, 24, 1],
          ![25, -14, 20, 1], ![12, 0, 26, 2], ![10, -12, 23, 1], ![13, -18, 20, 1],
          ![15, -14, 22, 1], ![15, -5, 25, 1], ![12, -10, 24, 2], ![10, -13, 23, 1],
          ![42, -21, 0, 21], ![20, -18, 20, 2], ![31, -25, 13, 1], ![20, -14, 22, 1],
          ![16, -13, 23, 1], ![17, -26, 15, 1], ![12, -16, 22, 2], ![33, -18, 18, 3],
          ![16, -16, 22, 1], ![8, 4, 28, 4], ![15, -23, 18, 1], ![8, -13, 24, 1],
          ![6, -8, 26, 1], ![7, -11, 25, 1], ![20, -20, 20, 2], ![12, -11, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -21, 20, 1], ![44, -22, 0, 22], ![18, 0, 27, 9], ![18, -13, 24, 1],
          ![23, -26, 16, 1], ![17, -16, 23, 1], ![24, -12, 24, 4], ![10, -17, 23, 1],
          ![8, -13, 25, 1], ![54, -24, 6, 6], ![15, -19, 22, 1], ![6, -5, 28, 1],
          ![18, -9, 26, 1], ![13, -11, 26, 1], ![26, -12, 24, 2], ![10, -9, 27, 1],
          ![12, -20, 22, 1], ![24, -22, 20, 2], ![21, -21, 21, 1], ![46, -23, 0, 23],
          ![30, -24, 18, 3], ![13, -15, 25, 1], ![22, -10, 26, 2], ![35, -28, 14, 7],
          ![8, -11, 27, 1], ![24, -32, 12, 4], ![16, -10, 27, 1], ![9, 0, 30, 3],
          ![16, -23, 21, 1], ![27, -19, 22, 1], ![4, -2, 30, 2], ![18, -18, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -8, 28, 1], ![16, -22, 22, 2], ![21, -5, 28, 1], ![12, -10, 28, 1],
          ![12, -21, 23, 1], ![18, -24, 21, 1], ![48, -24, 0, 24], ![23, -18, 24, 1],
          ![11, -16, 26, 1], ![12, -16, 26, 2], ![12, -14, 27, 1], ![16, -16, 26, 1],
          ![10, -12, 28, 1], ![33, -15, 24, 3], ![2, 4, 32, 2], ![12, -19, 25, 1],
          ![12, -15, 27, 1], ![22, -20, 24, 2], ![11, -13, 28, 1], ![16, -15, 27, 1],
          ![22, -10, 28, 1], ![15, -13, 28, 1], ![10, -8, 30, 2], ![15, -18, 26, 1],
          ![36, -15, 24, 3], ![8, 0, 32, 4], ![18, -20, 25, 1], ![8, -1, 32, 1],
          ![12, -9, 30, 1], ![13, -19, 26, 1], ![20, -28, 20, 2], ![54, -24, 12, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -13, 29, 1], ![24, -28, 20, 2], ![13, -13, 29, 1], ![18, -23, 24, 1],
          ![15, -10, 30, 1], ![10, -8, 31, 1], ![8, -4, 32, 4], ![23, -26, 22, 1],
          ![18, -13, 29, 1], ![2, 8, 34, 2], ![15, 6, 33, 3], ![10, -17, 28, 1],
          ![26, -26, 22, 1], ![15, -17, 28, 1], ![52, -26, 0, 26], ![8, -13, 30, 1],
          ![20, -30, 20, 1], ![36, -30, 18, 6], ![63, -28, 7, 7], ![8, -11, 31, 1],
          ![15, -18, 28, 1], ![17, -20, 27, 1], ![14, -22, 26, 2], ![18, -13, 30, 1],
          ![30, -13, 28, 1], ![40, -32, 16, 8], ![21, -20, 27, 1], ![17, -14, 30, 1],
          ![30, -24, 24, 3], ![15, -23, 26, 1], ![24, -22, 26, 2], ![10, -13, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -10, 32, 1], ![12, -2, 34, 2], ![22, 0, 33, 11], ![54, -27, 0, 27],
          ![17, -20, 28, 1], ![9, -14, 31, 1], ![28, -4, 32, 4], ![18, -24, 26, 1],
          ![19, -24, 26, 1], ![20, -24, 26, 2], ![17, -26, 25, 1], ![25, -14, 30, 1],
          ![26, -31, 21, 1], ![30, -24, 25, 1], ![48, -18, 24, 6], ![18, -28, 24, 1],
          ![28, -25, 25, 1], ![20, -28, 24, 2], ![30, -28, 23, 1], ![23, -28, 24, 1],
          ![30, -23, 26, 1], ![36, -30, 21, 3], ![10, -8, 34, 2], ![38, -19, 26, 1],
          ![16, -26, 26, 1], ![56, -28, 0, 28], ![15, -19, 30, 1], ![16, -23, 28, 1],
          ![28, -31, 22, 1], ![18, -28, 25, 1], ![24, -18, 30, 2], ![20, -19, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -33, 21, 3], ![12, -10, 34, 2], ![32, -26, 25, 1], ![11, -16, 32, 1],
          ![13, -16, 32, 1], ![26, -8, 33, 1], ![44, -24, 24, 4], ![21, -30, 24, 3],
          ![20, -29, 25, 1], ![30, -26, 26, 2], ![13, -23, 29, 1], ![16, -28, 26, 1],
          ![18, -23, 29, 1], ![11, -15, 33, 1], ![22, -16, 32, 2], ![25, -20, 30, 1],
          ![58, -29, 0, 29], ![12, -6, 36, 2], ![27, -12, 33, 3], ![26, -15, 32, 1],
          ![26, -28, 26, 1], ![28, -26, 27, 1], ![18, -18, 32, 2], ![6, -8, 36, 1],
          ![12, -11, 35, 1], ![24, 0, 36, 12], ![13, -23, 30, 1], ![10, -17, 33, 1],
          ![18, -23, 30, 1], ![15, -17, 33, 1], ![26, -32, 24, 2], ![22, -35, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -19, 32, 1], ![30, -16, 32, 2], ![23, -23, 30, 1], ![15, -24, 30, 1],
          ![45, -36, 18, 9], ![16, -18, 33, 1], ![72, -32, 8, 8], ![22, -29, 27, 1],
          ![8, -11, 36, 1], ![42, -32, 22, 2], ![13, -21, 32, 1], ![24, -24, 30, 3],
          ![21, -28, 28, 1], ![23, -31, 26, 1], ![32, -10, 34, 2], ![20, -25, 30, 1],
          ![10, -15, 35, 1], ![14, -12, 36, 2], ![21, -5, 37, 1], ![36, -25, 28, 1],
          ![42, -35, 21, 7], ![18, -24, 31, 1], ![30, -24, 30, 6], ![32, -15, 33, 1],
          ![26, -23, 31, 1], ![40, -32, 24, 4], ![18, -28, 29, 1], ![12, -21, 33, 1],
          ![28, -25, 30, 1], ![18, 0, 39, 3], ![32, -46, 12, 2], ![41, -28, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![62, -31, 0, 31], ![24, -18, 34, 2], ![21, -13, 36, 1], ![22, -21, 33, 1],
          ![19, -14, 36, 1], ![21, -10, 37, 1], ![12, 0, 40, 4], ![7, -10, 38, 1],
          ![18, -15, 36, 3], ![34, -32, 26, 2], ![21, -26, 31, 1], ![22, -31, 28, 1],
          ![19, -34, 26, 1], ![15, -23, 33, 1], ![20, -34, 26, 2], ![30, -27, 30, 3],
          ![17, -10, 38, 1], ![20, -16, 36, 2], ![21, -25, 32, 1], ![22, -25, 32, 1],
          ![10, -12, 38, 1], ![26, 0, 39, 13], ![30, -34, 26, 2], ![22, -29, 30, 1],
          ![16, -26, 32, 1], ![64, -32, 0, 32], ![18, -24, 33, 3], ![56, -21, 28, 7],
          ![22, -40, 22, 1], ![13, -16, 37, 1], ![24, -42, 20, 2], ![12, -21, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -25, 33, 1], ![12, 6, 42, 6], ![18, -16, 37, 1], ![8, -8, 40, 1],
          ![30, -29, 30, 1], ![25, -20, 35, 1], ![44, -20, 32, 4], ![22, -21, 35, 1],
          ![22, -35, 27, 1], ![30, -26, 32, 2], ![17, -26, 33, 1], ![26, -25, 33, 1],
          ![30, -30, 30, 3], ![17, -15, 38, 1], ![18, -28, 32, 2], ![10, -10, 40, 1],
          ![12, -16, 38, 1], ![22, -20, 36, 2], ![13, -21, 36, 1], ![66, -33, 0, 33],
          ![12, -19, 37, 1], ![15, -19, 37, 1], ![40, -28, 30, 2], ![10, -17, 38, 1],
          ![20, -29, 32, 1], ![48, -20, 32, 4], ![33, -38, 25, 1], ![18, -31, 31, 1],
          ![22, -16, 38, 1], ![25, -29, 32, 1], ![36, -18, 36, 6], ![11, -18, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, -34, 26, 1], ![32, -40, 24, 2], ![32, -26, 33, 1], ![21, -30, 32, 1],
          ![22, -30, 32, 1], ![81, -36, 9, 9], ![72, -32, 16, 4], ![20, -25, 35, 1],
          ![18, -21, 37, 1], ![34, -32, 30, 2], ![11, -11, 41, 1], ![32, -29, 32, 1],
          ![15, -14, 40, 1], ![26, -20, 37, 1], ![68, -34, 0, 34], ![18, -24, 36, 1],
          ![39, -18, 36, 3], ![20, -24, 36, 2], ![25, -37, 28, 1], ![26, -31, 32, 1],
          ![28, -25, 35, 1], ![21, -30, 33, 1], ![28, 0, 42, 14], ![36, -33, 30, 3],
          ![12, -16, 40, 1], ![20, 8, 44, 4], ![23, -35, 30, 1], ![16, -13, 41, 1],
          ![17, -16, 40, 1], ![9, -14, 41, 1], ![26, -32, 32, 2], ![28, -35, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -10, 42, 1], ![30, -24, 36, 2], ![33, -15, 39, 3], ![27, -20, 38, 1],
          ![22, -16, 40, 1], ![28, -34, 31, 1], ![48, -40, 24, 8], ![23, -26, 36, 1],
          ![13, -18, 40, 1], ![36, -48, 18, 6], ![37, -19, 37, 1], ![16, -25, 37, 1],
          ![16, -23, 38, 1], ![13, -16, 41, 1], ![20, -18, 40, 2], ![20, -29, 35, 1],
          ![12, -19, 40, 1], ![36, -32, 32, 2], ![18, -16, 41, 1], ![12, -14, 42, 1],
          ![6, -3, 45, 3], ![16, -26, 37, 1], ![42, -40, 26, 2], ![31, -26, 36, 1],
          ![20, -28, 36, 1], ![40, -32, 32, 4], ![20, -30, 35, 1], ![24, -33, 33, 3],
          ![18, -20, 40, 1], ![35, -28, 35, 7], ![20, -20, 40, 2], ![16, -25, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -35, 32, 1], ![24, -38, 30, 2], ![19, -29, 36, 1], ![23, -20, 40, 1],
          ![22, -25, 38, 1], ![13, -19, 41, 1], ![72, -36, 0, 36], ![18, -16, 42, 1],
          ![25, -14, 42, 1], ![20, -16, 42, 2], ![19, -19, 41, 1], ![33, -38, 30, 1],
          ![26, -36, 32, 1], ![18, -24, 39, 3], ![24, -8, 44, 2], ![22, -35, 33, 1],
          ![12, -15, 43, 1], ![24, -30, 36, 2], ![25, -38, 31, 1], ![16, -15, 43, 1],
          ![55, -44, 22, 11], ![17, -29, 37, 1], ![18, -18, 42, 2], ![33, -36, 32, 1],
          ![3, 6, 48, 3], ![64, -24, 32, 8], ![31, -35, 33, 1], ![34, -29, 36, 1],
          ![18, -33, 35, 1], ![17, -19, 42, 1], ![32, -30, 36, 2], ![33, -30, 36, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -28, 38, 1], ![30, -8, 44, 2], ![21, -30, 37, 1], ![74, -37, 0, 37],
          ![22, -24, 40, 1], ![40, -30, 35, 1], ![48, -40, 28, 4], ![26, -28, 38, 1],
          ![20, -37, 33, 1], ![36, -40, 30, 2], ![15, -12, 45, 3], ![20, -25, 40, 1],
          ![18, -31, 37, 1], ![21, -31, 37, 1], ![42, -36, 32, 2], ![18, -21, 42, 1],
          ![20, -33, 36, 1], ![12, 0, 48, 6], ![25, -25, 40, 1], ![17, -26, 40, 1],
          ![26, -20, 42, 1], ![18, -24, 41, 1], ![74, -42, 16, 2], ![22, -30, 38, 1],
          ![14, 7, 49, 7], ![32, -44, 28, 4], ![17, -14, 45, 1], ![28, -35, 35, 1],
          ![30, -42, 30, 3], ![13, -15, 45, 1], ![20, -34, 36, 2], ![27, -26, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -40, 32, 1], ![76, -38, 0, 38], ![22, -36, 35, 1], ![36, -42, 30, 3],
          ![10, -13, 46, 1], ![33, -25, 40, 1], ![28, -40, 32, 4], ![42, -41, 30, 1],
          ![32, -30, 38, 1], ![38, -18, 42, 2], ![26, -20, 43, 1], ![9, -14, 46, 1],
          ![30, -48, 26, 1], ![16, -10, 47, 1], ![12, -6, 48, 6], ![22, -24, 42, 1],
          ![60, -37, 28, 1], ![14, -20, 44, 2], ![26, -40, 33, 1], ![36, -30, 38, 1],
          ![16, -25, 42, 1], ![3, 12, 51, 3], ![34, -38, 34, 2], ![37, -20, 42, 1],
          ![27, -24, 42, 1], ![36, -16, 44, 4], ![25, -29, 40, 1], ![11, -16, 46, 1],
          ![13, -16, 46, 1], ![21, -35, 37, 1], ![30, -36, 36, 2], ![42, -21, 42, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![78, -39, 0, 39], ![20, -30, 40, 2], ![27, -35, 37, 1], ![26, -23, 43, 1],
          ![23, -26, 42, 1], ![25, -28, 41, 1], ![32, 0, 48, 16], ![54, -45, 27, 9],
          ![32, -29, 40, 1], ![22, -22, 44, 2], ![19, -29, 41, 1], ![12, -15, 47, 1],
          ![11, -18, 46, 1], ![23, -29, 41, 1], ![32, -20, 44, 2], ![22, -25, 43, 1],
          ![12, -21, 45, 1], ![44, -38, 34, 2], ![21, -33, 39, 3], ![20, -18, 46, 1],
          ![31, -26, 42, 1], ![17, -26, 43, 1], ![18, -28, 42, 2], ![30, -38, 36, 1],
          ![22, -21, 45, 1], ![60, -48, 24, 12], ![19, -19, 46, 1], ![33, -14, 46, 1],
          ![26, -43, 33, 1], ![31, -35, 38, 1], ![32, -22, 44, 2], ![22, -36, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -23, 43, 1], ![44, -50, 26, 2], ![21, -31, 41, 1], ![18, -33, 40, 1],
          ![36, -33, 39, 3], ![23, -33, 40, 1], ![32, -32, 40, 4], ![26, -31, 41, 1],
          ![52, -40, 32, 1], ![24, -20, 46, 2], ![31, -45, 32, 1], ![18, -3, 51, 3],
          ![20, -37, 38, 1], ![21, -28, 43, 1], ![24, -40, 36, 2], ![30, -29, 42, 1],
          ![20, -34, 40, 1], ![44, -18, 44, 2], ![25, -28, 43, 1], ![25, -34, 40, 1],
          ![27, -30, 42, 1], ![15, -17, 48, 1], ![42, -6, 48, 6], ![18, -31, 42, 1],
          ![36, -61, 16, 1], ![40, -32, 40, 8], ![42, -56, 21, 7], ![20, -25, 45, 1],
          ![16, -23, 46, 1], ![30, -36, 39, 3], ![26, -16, 48, 2], ![20, -23, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![82, -41, 0, 41], ![50, -28, 40, 2], ![17, -30, 43, 1], ![28, -35, 40, 1],
          ![8, -13, 50, 1], ![99, -44, 11, 11], ![24, 0, 52, 4], ![18, -24, 46, 1],
          ![72, -27, 36, 9], ![20, -24, 46, 2], ![52, -34, 37, 1], ![37, -34, 40, 1],
          ![10, -14, 50, 1], ![28, -34, 41, 1], ![26, -36, 40, 2], ![30, -42, 36, 3],
          ![22, -31, 43, 1], ![30, -28, 44, 2], ![25, -44, 35, 1], ![36, -33, 41, 1],
          ![10, -15, 50, 1], ![34, 0, 51, 17], ![30, -10, 50, 2], ![26, -40, 38, 1],
          ![12, -21, 48, 1], ![24, -20, 48, 4], ![15, -12, 51, 3], ![16, -26, 46, 1],
          ![18, -26, 46, 1], ![43, -41, 36, 1], ![20, -26, 46, 2], ![26, -20, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -34, 42, 1], ![84, -42, 0, 42], ![35, -23, 46, 1], ![38, -41, 37, 1],
          ![22, -41, 38, 1], ![17, -29, 45, 1], ![40, -36, 40, 4], ![20, -33, 43, 1],
          ![22, -29, 45, 1], ![62, -50, 26, 2], ![21, -35, 42, 1], ![32, -34, 42, 1],
          ![36, -27, 45, 3], ![28, -18, 49, 1], ![40, -28, 44, 2], ![34, -44, 36, 1],
          ![20, -23, 48, 1], ![32, -26, 46, 2], ![20, -30, 45, 1], ![18, -15, 51, 3],
          ![21, -28, 46, 1], ![31, -35, 42, 1], ![34, -52, 30, 2], ![21, -36, 42, 1],
          ![23, -36, 42, 1], ![24, -32, 44, 4], ![17, -19, 50, 1], ![40, -17, 48, 1],
          ![50, -29, 42, 1], ![17, -31, 45, 1], ![66, -36, 36, 6], ![22, -31, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -14, 52, 1], ![32, -32, 44, 2], ![17, -25, 48, 1], ![86, -43, 0, 43],
          ![18, -20, 50, 1], ![45, -39, 39, 3], ![16, 8, 56, 8], ![65, -52, 26, 13],
          ![12, -15, 52, 1], ![30, -46, 36, 2], ![23, -39, 41, 1], ![23, -20, 50, 1],
          ![33, -40, 40, 1], ![23, -23, 49, 1], ![16, -26, 48, 2], ![32, -31, 45, 1],
          ![33, -24, 48, 3], ![12, -16, 52, 2], ![27, -41, 40, 1], ![16, -16, 52, 1],
          ![30, -19, 50, 1], ![33, -39, 41, 1], ![14, -22, 50, 2], ![18, -9, 54, 3],
          ![32, -41, 40, 1], ![40, -40, 40, 4], ![40, -38, 41, 1], ![32, -25, 48, 1],
          ![14, 0, 56, 7], ![37, -31, 45, 1], ![24, -22, 50, 2], ![28, -31, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -21, 48, 1], ![24, -42, 40, 2], ![27, -27, 48, 3], ![16, -28, 48, 1],
          ![30, -37, 43, 1], ![31, -31, 46, 1], ![88, -44, 0, 44], ![18, -21, 51, 1],
          ![26, -41, 41, 1], ![36, 0, 54, 18], ![21, -38, 43, 1], ![12, -19, 52, 1],
          ![26, -28, 48, 1], ![31, -41, 41, 1], ![36, -26, 48, 2], ![20, -33, 46, 1],
          ![28, -43, 40, 1], ![46, -52, 32, 2], ![23, -35, 45, 1], ![10, -17, 53, 1],
          ![39, -48, 36, 3], ![32, -30, 47, 1], ![34, -32, 46, 2], ![20, -25, 50, 1],
          ![28, -31, 47, 1], ![48, -24, 48, 8], ![33, -49, 36, 1], ![45, -24, 48, 3],
          ![19, -34, 46, 1], ![18, -28, 49, 1], ![20, -34, 46, 2], ![26, -41, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -26, 50, 1], ![16, -26, 50, 2], ![47, -41, 40, 1], ![14, -7, 56, 7],
          ![22, -26, 50, 1], ![18, -24, 51, 1], ![108, -48, 12, 12], ![8, -13, 55, 1],
          ![35, -44, 40, 1], ![30, -38, 44, 2], ![31, -43, 41, 1], ![36, -31, 47, 1],
          ![27, -26, 50, 1], ![63, -48, 33, 3], ![12, -10, 56, 2], ![34, -34, 46, 1],
          ![30, -45, 40, 1], ![36, -18, 52, 2], ![17, -20, 53, 1], ![28, -21, 52, 1],
          ![40, -35, 45, 1], ![20, -34, 47, 1], ![26, -22, 52, 2], ![21, -36, 46, 1],
          ![48, -15, 51, 3], ![52, -24, 48, 4], ![16, -26, 51, 1], ![23, -28, 50, 1],
          ![18, -18, 54, 1], ![21, -26, 51, 1], ![20, -18, 54, 2], ![21, -18, 54, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -49, 37, 1], ![24, -40, 44, 2], ![21, -33, 48, 1], ![22, -35, 47, 1],
          ![20, -29, 50, 1], ![25, -33, 48, 1], ![48, -44, 40, 4], ![28, -13, 55, 1],
          ![37, -26, 50, 1], ![42, -42, 42, 2], ![45, -36, 45, 9], ![9, -14, 56, 1],
          ![25, -44, 42, 1], ![21, -25, 52, 1], ![92, -46, 0, 46], ![18, -30, 50, 1],
          ![20, -30, 50, 1], ![60, -48, 36, 6], ![13, -11, 57, 1], ![21, -38, 46, 1],
          ![30, -24, 52, 1], ![28, -46, 41, 1], ![26, -30, 50, 2], ![32, -29, 50, 1],
          ![21, -26, 52, 1], ![44, -20, 52, 4], ![26, -28, 51, 1], ![18, -33, 49, 1],
          ![48, -69, 18, 3], ![23, -33, 49, 1], ![70, -56, 28, 14], ![26, -26, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -35, 48, 1], ![16, -22, 54, 2], ![38, 0, 57, 19], ![36, -27, 51, 3],
          ![35, -38, 46, 1], ![17, -25, 53, 1], ![48, -64, 24, 8], ![36, -45, 42, 1],
          ![40, -33, 48, 1], ![32, -20, 54, 2], ![13, -23, 54, 1], ![40, -43, 43, 1],
          ![18, -23, 54, 1], ![33, -39, 46, 1], ![18, 0, 60, 6], ![34, -39, 46, 1],
          ![26, -25, 53, 1], ![32, -46, 42, 2], ![23, -23, 54, 1], ![94, -47, 0, 47],
          ![26, -45, 43, 1], ![51, -48, 39, 3], ![54, -38, 44, 2], ![34, -29, 51, 1],
          ![20, -37, 48, 1], ![8, -4, 60, 4], ![25, -37, 48, 1], ![22, -39, 47, 1],
          ![28, -23, 54, 1], ![25, -14, 57, 1], ![36, -36, 48, 2], ![36, -45, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -51, 39, 3], ![32, -16, 56, 2], ![27, -29, 52, 1], ![20, -34, 50, 1],
          ![22, -34, 50, 1], ![49, -7, 56, 7], ![32, -44, 44, 4], ![30, -24, 54, 3],
          ![25, -38, 48, 1], ![42, -10, 56, 2], ![22, -40, 47, 1], ![34, -49, 41, 1],
          ![26, -30, 52, 1], ![13, -21, 56, 1], ![24, -20, 56, 2], ![31, -38, 48, 1],
          ![18, -21, 56, 1], ![24, -42, 46, 2], ![45, -51, 39, 3], ![36, -31, 51, 1],
          ![38, -41, 46, 1], ![25, -44, 45, 1], ![36, -48, 42, 2], ![66, -55, 33, 11],
          ![26, -31, 52, 1], ![96, -48, 0, 48], ![37, -55, 37, 1], ![28, -31, 52, 1],
          ![28, -41, 47, 1], ![37, -40, 47, 1], ![46, -36, 48, 2], ![22, -36, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, -49, 41, 1], ![22, -32, 52, 2], ![21, -30, 53, 1], ![27, -36, 50, 1],
          ![36, -63, 30, 3], ![28, -38, 49, 1], ![24, -32, 52, 4], ![20, -17, 58, 1],
          ![23, -28, 54, 1], ![24, -28, 54, 2], ![13, -21, 57, 1], ![18, 9, 63, 9],
          ![36, -43, 46, 1], ![17, -31, 53, 1], ![32, -32, 52, 2], ![22, -31, 53, 1],
          ![28, -44, 46, 1], ![20, -24, 56, 2], ![117, -52, 13, 13], ![22, -41, 48, 1],
          ![40, -35, 50, 1], ![27, -41, 48, 1], ![66, -30, 48, 6], ![34, -44, 46, 1],
          ![37, -50, 42, 1], ![4, 8, 64, 4], ![21, -36, 51, 1], ![32, -41, 48, 1],
          ![23, -38, 50, 1], ![45, -39, 48, 3], ![24, -38, 50, 2], ![27, -34, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![98, -49, 0, 49], ![24, -30, 54, 2], ![37, -46, 45, 1], ![25, -42, 48, 1],
          ![30, -34, 52, 1], ![37, -41, 48, 1], ![44, -40, 48, 4], ![30, -42, 48, 1],
          ![27, -42, 48, 3], ![22, -26, 56, 2], ![32, -50, 43, 1], ![26, -35, 52, 1],
          ![33, -24, 56, 1], ![27, -39, 50, 1], ![32, -30, 54, 2], ![33, -30, 54, 3],
          ![28, -46, 46, 1], ![44, -20, 56, 2], ![44, -34, 51, 1], ![26, -43, 48, 1],
          ![32, -39, 50, 1], ![31, -33, 53, 1], ![30, -26, 56, 2], ![68, -23, 49, 1],
          ![47, -40, 48, 1], ![20, -16, 60, 4], ![60, -42, 45, 3], ![28, -36, 52, 1],
          ![30, -29, 55, 1], ![15, -23, 58, 1], ![30, -36, 52, 2], ![21, -28, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -36, 52, 1], ![72, -30, 48, 6], ![16, -26, 57, 1], ![40, -55, 40, 1],
          ![18, -33, 54, 1], ![21, -26, 57, 1], ![16, 0, 64, 8], ![77, -42, 42, 7],
          ![22, -31, 55, 1], ![36, -40, 50, 2], ![19, -29, 56, 1], ![36, -36, 52, 1],
          ![54, -27, 54, 9], ![23, -43, 49, 1], ![16, -2, 64, 2], ![28, -43, 49, 1],
          ![31, -28, 56, 1], ![24, -18, 60, 2], ![22, -36, 53, 1], ![48, -60, 36, 3],
          ![16, -25, 58, 1], ![33, -43, 49, 1], ![26, -38, 52, 2], ![30, -54, 42, 1],
          ![88, -33, 44, 11], ![40, -56, 40, 4], ![28, -50, 45, 1], ![35, -28, 56, 1],
          ![18, -20, 60, 1], ![37, -35, 53, 1], ![108, -48, 24, 6], ![26, -25, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -37, 53, 1], ![16, -26, 58, 2], ![25, -37, 53, 1], ![18, -31, 56, 1],
          ![27, -46, 48, 1], ![51, -48, 45, 3], ![48, -56, 40, 4], ![28, -41, 51, 1],
          ![20, -29, 57, 1], ![26, -26, 58, 2], ![37, -36, 53, 1], ![32, -39, 52, 1],
          ![27, -26, 58, 1], ![25, -29, 57, 1], ![36, -46, 48, 2], ![13, -16, 62, 1],
          ![102, -51, 0, 51], ![30, -20, 60, 2], ![25, -34, 55, 1], ![27, -40, 52, 1],
          ![36, -41, 51, 1], ![21, -30, 57, 1], ![20, -16, 62, 2], ![30, -36, 54, 3],
          ![16, -28, 58, 1], ![16, -8, 64, 8], ![42, -36, 53, 1], ![18, -23, 60, 1],
          ![30, -44, 50, 1], ![32, -34, 55, 1], ![46, -52, 44, 2], ![25, -28, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -31, 56, 1], ![36, -26, 58, 2], ![42, 0, 63, 21], ![28, -41, 52, 1],
          ![37, -40, 52, 1], ![51, -61, 37, 1], ![4, 16, 68, 4], ![26, -31, 57, 1],
          ![30, -43, 51, 1], ![30, 12, 66, 6], ![33, -41, 52, 1], ![31, -28, 58, 1],
          ![19, -34, 56, 1], ![22, -40, 53, 1], ![20, -34, 56, 2], ![25, -24, 60, 1],
          ![28, -38, 54, 1], ![52, -52, 44, 2], ![36, -30, 57, 1], ![21, -30, 58, 1],
          ![39, -48, 48, 3], ![33, -31, 57, 1], ![30, -34, 56, 2], ![10, -17, 63, 1],
          ![33, -38, 54, 1], ![104, -52, 0, 52], ![25, -25, 60, 1], ![45, -36, 54, 3],
          ![20, -23, 61, 1], ![34, -44, 51, 1], ![16, -26, 60, 2], ![34, -34, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -51, 47, 1], ![40, -60, 40, 2], ![43, -53, 45, 1], ![50, -59, 40, 1],
          ![38, -38, 54, 1], ![18, -24, 61, 1], ![72, -60, 36, 12], ![26, -20, 62, 1],
          ![40, -28, 58, 1], ![126, -56, 14, 14], ![20, -34, 57, 1], ![32, -50, 48, 1],
          ![26, -36, 56, 1], ![54, -72, 27, 9], ![16, -22, 62, 2], ![36, -53, 46, 1],
          ![36, -50, 48, 1], ![30, -36, 56, 2], ![31, -23, 61, 1], ![31, -36, 56, 1],
          ![30, -44, 52, 1], ![33, -38, 55, 1], ![34, -40, 54, 2], ![33, -36, 56, 1],
          ![30, -27, 60, 3], ![28, -44, 52, 4], ![37, -59, 42, 1], ![35, -44, 52, 1],
          ![26, -35, 57, 1], ![25, -43, 53, 1], ![36, -26, 60, 2], ![54, -48, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, -34, 56, 1], ![60, -26, 56, 2], ![17, -29, 60, 1], ![106, -53, 0, 53],
          ![17, -24, 62, 1], ![31, -45, 52, 1], ![80, -64, 32, 16], ![46, -50, 48, 1],
          ![25, -38, 56, 1], ![42, -40, 54, 2], ![63, -60, 39, 3], ![32, -60, 42, 1],
          ![42, -44, 52, 1], ![30, -40, 55, 1], ![34, -28, 60, 2], ![18, -30, 60, 1],
          ![20, -30, 60, 1], ![60, -48, 48, 6], ![33, -40, 55, 1], ![28, -46, 52, 1],
          ![22, -25, 62, 1], ![33, -36, 57, 1], ![30, -46, 52, 2], ![22, -41, 55, 1],
          ![33, -46, 52, 1], ![48, -44, 52, 4], ![23, -43, 54, 1], ![16, -26, 62, 1],
          ![30, -30, 60, 3], ![26, -28, 61, 1], ![20, -26, 62, 2], ![32, -41, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -50, 50, 1], ![24, -20, 64, 2], ![19, -29, 61, 1], ![36, -57, 45, 3],
          ![70, -56, 42, 7], ![23, -29, 61, 1], ![24, -4, 68, 4], ![46, -43, 53, 1],
          ![41, -46, 52, 1], ![44, 0, 66, 22], ![37, -20, 63, 1], ![32, -55, 47, 1],
          ![38, -43, 54, 1], ![15, -19, 65, 1], ![108, -54, 0, 54], ![16, -25, 63, 1],
          ![40, -29, 60, 1], ![34, -40, 56, 2], ![27, -51, 50, 1], ![57, -50, 48, 1],
          ![20, -37, 58, 1], ![30, -24, 63, 3], ![18, -28, 62, 2], ![42, -41, 55, 1],
          ![18, -33, 60, 1], ![56, -8, 64, 8], ![23, -33, 60, 1], ![28, -53, 49, 1],
          ![18, -31, 61, 1], ![21, -31, 61, 1], ![36, -48, 52, 2], ![57, -60, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -12, 66, 3], ![38, -48, 52, 2], ![17, -14, 67, 1], ![21, -38, 58, 1],
          ![22, -29, 62, 1], ![26, -40, 57, 1], ![40, -48, 52, 4], ![36, -45, 54, 3],
          ![30, -49, 52, 1], ![34, -52, 50, 2], ![33, -33, 60, 1], ![21, 0, 70, 7],
          ![27, -34, 60, 1], ![35, -49, 52, 1], ![50, -28, 60, 2], ![32, -19, 65, 1],
          ![21, -30, 62, 1], ![52, -62, 42, 2], ![27, -27, 63, 3], ![42, -55, 48, 1],
          ![35, -38, 58, 1], ![47, -35, 58, 1], ![60, -48, 50, 2], ![27, -30, 62, 1],
          ![20, -33, 61, 1], ![96, -36, 48, 12], ![31, -41, 57, 1], ![28, -35, 60, 1],
          ![18, -31, 62, 1], ![21, -31, 62, 1], ![36, -56, 48, 2], ![31, -30, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -50, 52, 1], ![56, -50, 50, 2], ![41, -40, 57, 1], ![30, -33, 61, 1],
          ![48, -45, 54, 3], ![31, -33, 61, 1], ![40, -56, 48, 4], ![52, -59, 45, 1],
          ![28, -44, 56, 1], ![60, -56, 46, 2], ![22, -24, 65, 1], ![45, -12, 66, 3],
          ![42, -50, 52, 1], ![28, -34, 61, 1], ![46, -56, 48, 2], ![34, -44, 56, 1],
          ![28, -48, 54, 1], ![60, -46, 52, 2], ![43, -31, 61, 1], ![36, -40, 58, 1],
          ![33, -48, 54, 1], ![57, -45, 53, 1], ![72, -60, 42, 6], ![38, -44, 56, 1],
          ![40, -35, 60, 1], ![20, -16, 68, 4], ![15, -23, 66, 1], ![10, -17, 68, 1],
          ![38, -48, 54, 1], ![54, -60, 45, 3], ![76, -38, 52, 2], ![40, -53, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -25, 65, 1], ![32, -52, 52, 2], ![32, -30, 63, 1], ![25, -42, 58, 1],
          ![42, -40, 58, 1], ![25, -44, 57, 1], ![112, -56, 0, 56], ![22, -34, 62, 1],
          ![63, -54, 48, 3], ![30, -38, 60, 2], ![55, -44, 55, 11], ![30, -19, 67, 1],
          ![31, -46, 56, 1], ![36, -30, 63, 1], ![32, -46, 56, 2], ![18, 0, 72, 9],
          ![50, -43, 56, 1], ![56, -62, 44, 2], ![33, -48, 55, 1], ![36, -46, 56, 1],
          ![26, -43, 58, 1], ![46, 0, 69, 23], ![36, -56, 50, 2], ![85, -68, 34, 17],
          ![30, -39, 60, 1], ![48, -36, 60, 4], ![111, -63, 24, 3], ![32, -45, 57, 1],
          ![35, -34, 62, 1], ![33, -58, 49, 1], ![40, -38, 60, 2], ![18, -26, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![47, -36, 60, 1], ![48, -66, 42, 6], ![21, -38, 61, 1], ![12, -14, 70, 1],
          ![78, -65, 39, 13], ![48, -54, 51, 1], ![24, -20, 68, 4], ![26, -36, 62, 1],
          ![51, -40, 58, 1], ![64, -52, 50, 2], ![25, -29, 65, 1], ![40, -34, 62, 1],
          ![30, -51, 54, 3], ![77, -35, 56, 7], ![22, -32, 64, 2], ![40, -49, 55, 1],
          ![35, -40, 60, 1], ![26, -32, 64, 2], ![23, -39, 61, 1], ![114, -57, 0, 57],
          ![16, -25, 67, 1], ![33, -50, 55, 1], ![52, -16, 66, 2], ![38, -40, 60, 1],
          ![16, -28, 66, 1], ![88, -48, 48, 8], ![45, -43, 58, 1], ![36, -55, 52, 1],
          ![10, -13, 71, 1], ![33, -39, 61, 1], ![42, -60, 48, 6], ![34, -39, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![60, -38, 58, 1], ![40, -58, 50, 2], ![33, -49, 56, 1], ![34, -49, 56, 1],
          ![58, -48, 54, 1], ![57, -27, 63, 3], ![60, -52, 52, 4], ![27, -46, 58, 1],
          ![46, -53, 53, 1], ![26, -46, 58, 2], ![53, -48, 55, 1], ![32, -46, 58, 1],
          ![28, -53, 54, 1], ![45, -50, 55, 1], ![32, -56, 52, 2], ![42, -45, 58, 1],
          ![18, -9, 72, 9], ![36, -46, 58, 2], ![23, -41, 61, 1], ![26, -41, 61, 1],
          ![20, -37, 63, 1], ![27, -39, 62, 1], ![22, -30, 66, 2], ![21, -30, 66, 3],
          ![44, -49, 56, 1], ![44, -32, 64, 4], ![21, -25, 68, 1], ![18, -33, 65, 1],
          ![30, -37, 63, 1], ![27, -49, 57, 1], ![50, -40, 60, 2], ![42, -46, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -49, 57, 1], ![116, -58, 0, 58], ![51, -57, 51, 3], ![28, -51, 56, 1],
          ![25, -44, 60, 1], ![25, -38, 63, 1], ![24, -12, 72, 4], ![30, -44, 60, 1],
          ![84, -35, 56, 7], ![54, -24, 66, 6], ![20, -34, 65, 1], ![32, -40, 62, 1],
          ![30, -48, 58, 1], ![25, -34, 65, 1], ![52, -30, 64, 2], ![40, -39, 62, 1],
          ![32, -25, 68, 1], ![52, -56, 52, 2], ![32, -50, 57, 1], ![36, -48, 58, 1],
          ![45, -54, 54, 3], ![25, -45, 60, 1], ![56, -52, 54, 2], ![30, -43, 61, 1],
          ![30, -45, 60, 1], ![36, -36, 64, 4], ![23, -35, 65, 1], ![30, -45, 60, 3],
          ![32, -29, 67, 1], ![61, -56, 51, 1], ![12, -16, 72, 2], ![28, -35, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![46, -51, 56, 1], ![24, -22, 70, 2], ![40, -38, 63, 1], ![18, -31, 67, 1],
          ![25, -28, 68, 1], ![26, -40, 63, 1], ![48, 0, 72, 24], ![27, -46, 60, 1],
          ![32, -59, 52, 1], ![26, -46, 60, 2], ![31, -53, 56, 1], ![32, -46, 60, 1],
          ![19, -34, 66, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Witnesses :
    Fin 44 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block043Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045_checked :
    ∀ b : Fin 44,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Block043_checked

/-- The checked finite certificate for representative 045. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative045_checked

/-- Escalation code for representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 8)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 0, 1], ![4, -2, 0, 2], ![5, -1, 2, 1], ![6, -3, 0, 3], ![2, 0, 4, 1],
          ![5, -1, 4, 1], ![8, -4, 0, 4], ![5, -5, 3, 1], ![9, -4, 3, 1], ![10, -2, 4, 2],
          ![7, -5, 4, 1], ![5, -6, 4, 1], ![5, -5, 5, 1], ![4, -1, 7, 1], ![12, -6, 0, 6],
          ![3, -3, 7, 1], ![3, 0, 8, 1], ![4, 0, 8, 2], ![10, -1, 7, 1], ![14, -7, 0, 7],
          ![2, 0, 9, 1], ![15, -3, 6, 3], ![10, -2, 8, 2], ![5, -7, 7, 1], ![8, -5, 8, 1],
          ![16, -8, 0, 8], ![10, -1, 9, 1], ![11, 0, 9, 1], ![7, -5, 9, 1],
          ![8, -9, 7, 1], ![10, -10, 6, 2], ![7, -4, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -9, 0, 9], ![18, -8, 6, 2], ![9, -9, 8, 1], ![7, -8, 9, 1], ![9, -8, 9, 1],
          ![5, -1, 12, 1], ![20, -4, 8, 4], ![6, 0, 12, 3], ![10, -12, 7, 1],
          ![14, -10, 8, 2], ![15, -5, 10, 1], ![8, -4, 12, 1], ![9, -4, 12, 1],
          ![22, -13, 3, 1], ![10, -12, 8, 2], ![8, -10, 10, 1], ![22, -11, 0, 11],
          ![10, -10, 10, 2], ![15, -3, 12, 3], ![10, -7, 12, 1], ![9, 2, 14, 1],
          ![10, -5, 13, 1], ![8, -2, 14, 2], ![3, 0, 15, 1], ![8, -9, 12, 1],
          ![24, -12, 0, 12], ![7, -5, 14, 1], ![7, -8, 13, 1], ![5, -6, 14, 1],
          ![13, -13, 10, 1], ![6, -6, 14, 2], ![9, -9, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -11, 12, 1], ![6, 0, 16, 2], ![8, -5, 15, 1], ![26, -13, 0, 13],
          ![15, -15, 9, 3], ![19, -9, 12, 1], ![8, 0, 16, 4], ![13, -5, 15, 1],
          ![8, -13, 12, 1], ![20, -2, 14, 2], ![13, -13, 12, 1], ![27, -12, 9, 3],
          ![7, -6, 16, 1], ![10, -1, 17, 1], ![28, -14, 0, 14], ![9, -13, 13, 1],
          ![8, -4, 17, 1], ![4, 0, 18, 2], ![14, -13, 13, 1], ![18, -19, 8, 1],
          ![5, -6, 17, 1], ![20, -5, 15, 1], ![30, -6, 12, 6], ![5, -7, 17, 1],
          ![12, -13, 14, 1], ![20, -4, 16, 4], ![5, -5, 18, 1], ![8, -8, 17, 1],
          ![15, -15, 13, 1], ![21, -15, 12, 3], ![10, -14, 14, 2], ![9, -9, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -11, 16, 1], ![16, -10, 16, 2], ![14, -21, 9, 1], ![13, -18, 12, 1],
          ![7, -8, 18, 1], ![7, -1, 20, 1], ![32, -16, 0, 16], ![9, -11, 17, 1],
          ![15, -18, 12, 3], ![20, -2, 18, 2], ![18, -9, 17, 1], ![7, -4, 20, 1],
          ![8, -10, 18, 1], ![5, -5, 20, 1], ![22, 0, 18, 2], ![15, -15, 15, 3],
          ![15, -12, 17, 1], ![14, -10, 18, 2], ![3, 7, 22, 1], ![34, -17, 0, 17],
          ![24, -24, 7, 1], ![35, -7, 14, 7], ![16, -18, 14, 2], ![11, -10, 19, 1],
          ![8, -8, 20, 1], ![20, -20, 12, 4], ![12, -3, 21, 3], ![12, -13, 18, 1],
          ![13, -8, 20, 1], ![22, -5, 19, 1], ![14, -8, 20, 2], ![9, -14, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -10, 20, 1], ![36, -18, 0, 18], ![15, -9, 20, 1], ![15, -16, 17, 1],
          ![9, -13, 19, 1], ![12, -13, 19, 1], ![36, -16, 12, 4], ![9, -6, 22, 1],
          ![13, -20, 15, 1], ![18, -18, 16, 2], ![19, -21, 14, 1], ![10, -7, 22, 1],
          ![9, -9, 21, 3], ![29, -21, 12, 1], ![14, -16, 18, 2], ![7, -11, 21, 1],
          ![38, -19, 0, 19], ![18, -16, 18, 2], ![9, -9, 22, 1], ![9, 0, 24, 3],
          ![10, -14, 20, 1], ![13, -9, 22, 1], ![10, -2, 24, 2], ![12, -18, 18, 1],
          ![14, -18, 18, 1], ![40, -8, 16, 8], ![7, -5, 24, 1], ![10, -11, 22, 1],
          ![12, -8, 23, 1], ![8, -9, 23, 1], ![12, 0, 24, 6], ![10, -6, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -12, 22, 1], ![20, -24, 14, 2], ![14, -21, 17, 1], ![20, -15, 20, 1],
          ![15, -12, 22, 1], ![30, -3, 21, 3], ![28, -20, 16, 4], ![15, -10, 23, 1],
          ![12, -8, 24, 1], ![30, -10, 20, 2], ![27, -21, 16, 1], ![12, -16, 21, 1],
          ![13, -14, 22, 1], ![24, -21, 17, 1], ![16, -8, 24, 2], ![12, -20, 19, 1],
          ![42, -21, 0, 21], ![18, -8, 24, 2], ![12, -13, 23, 1], ![12, -19, 20, 1],
          ![5, -1, 27, 1], ![18, -5, 25, 1], ![44, -26, 6, 2], ![6, 0, 27, 3],
          ![13, -14, 23, 1], ![20, -24, 16, 4], ![20, -5, 25, 1], ![10, -10, 25, 1],
          ![15, -9, 25, 1], ![9, -13, 24, 1], ![16, -20, 20, 2], ![7, -11, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -13, 24, 1], ![44, -22, 0, 22], ![45, -9, 18, 9], ![5, -6, 27, 1],
          ![13, -18, 22, 1], ![20, -9, 25, 1], ![20, -20, 20, 4], ![5, -7, 27, 1],
          ![18, -18, 22, 1], ![30, -6, 24, 6], ![8, -13, 25, 1], ![14, -19, 22, 1],
          ![13, -13, 25, 1], ![12, -21, 21, 1], ![20, -14, 24, 2], ![10, -16, 24, 1],
          ![10, -14, 25, 1], ![18, 4, 28, 2], ![18, -13, 25, 1], ![46, -23, 0, 23],
          ![15, -21, 21, 3], ![14, -9, 27, 1], ![20, -10, 26, 2], ![14, 0, 28, 7],
          ![20, -16, 24, 1], ![16, -4, 28, 4], ![15, -21, 22, 1], ![24, -15, 24, 3],
          ![19, -19, 23, 1], ![19, -21, 22, 1], ![6, 0, 30, 2], ![15, -20, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -12, 27, 1], ![16, -18, 24, 2], ![15, -25, 20, 1], ![8, -10, 28, 1],
          ![10, -10, 28, 1], ![8, -13, 27, 1], ![48, -24, 0, 24], ![13, -13, 27, 1],
          ![7, -8, 29, 1], ![14, -10, 28, 2], ![5, -5, 30, 1], ![9, -14, 27, 1],
          ![20, -12, 27, 1], ![30, -3, 27, 3], ![14, -16, 26, 2], ![22, -26, 20, 1],
          ![18, -29, 18, 1], ![10, -12, 28, 2], ![30, -1, 27, 1], ![14, -21, 24, 1],
          ![17, -19, 25, 1], ![23, -9, 28, 1], ![26, -26, 20, 2], ![9, -11, 29, 1],
          ![33, 0, 27, 3], ![12, -12, 28, 4], ![17, -13, 28, 1], ![13, -14, 28, 1],
          ![14, -14, 28, 1], ![19, -13, 28, 1], ![18, -18, 26, 2], ![21, -15, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -15, 28, 1], ![20, -22, 24, 2], ![15, -9, 30, 1], ![14, -23, 24, 1],
          ![13, -10, 30, 1], ![14, -13, 29, 1], ![12, 0, 32, 4], ![15, -25, 23, 1],
          ![12, -11, 30, 1], ![16, -10, 30, 2], ![24, -27, 21, 3], ![18, -10, 30, 1],
          ![19, -13, 29, 1], ![25, -29, 20, 1], ![52, -26, 0, 26], ![11, -15, 29, 1],
          ![22, -9, 30, 1], ![30, -30, 18, 6], ![35, -7, 28, 7], ![10, -7, 32, 1],
          ![17, -15, 29, 1], ![17, -25, 24, 1], ![38, -18, 24, 2], ![14, -16, 29, 1],
          ![10, -14, 30, 1], ![16, 0, 32, 8], ![8, -5, 33, 1], ![15, -14, 30, 1],
          ![21, -12, 30, 3], ![14, -21, 27, 1], ![26, -10, 30, 2], ![19, -26, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -19, 28, 1], ![16, -26, 24, 2], ![55, -11, 22, 11], ![54, -27, 0, 27],
          ![12, -18, 29, 1], ![20, -25, 25, 1], ![40, -4, 28, 4], ![17, -18, 29, 1],
          ![20, -15, 30, 1], ![26, -26, 24, 2], ![7, -5, 34, 1], ![28, -29, 22, 1],
          ![10, -12, 32, 1], ![18, -29, 23, 1], ![54, -24, 18, 6], ![13, -9, 33, 1],
          ![15, -12, 32, 1], ![14, -12, 32, 2], ![24, -29, 23, 1], ![12, -20, 29, 1],
          ![13, -18, 30, 1], ![27, -27, 24, 3], ![20, -2, 34, 2], ![7, -8, 34, 1],
          ![9, -14, 32, 1], ![56, -28, 0, 28], ![20, -37, 17, 1], ![12, -19, 30, 1],
          ![15, -21, 29, 1], ![10, -5, 35, 1], ![18, -26, 26, 2], ![19, -21, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -24, 27, 3], ![16, -8, 34, 2], ![33, -33, 20, 1], ![13, -20, 30, 1],
          ![15, -20, 30, 1], ![14, -13, 33, 1], ![8, 0, 36, 4], ![27, -24, 27, 3],
          ![15, -16, 32, 1], ![28, -26, 26, 2], ![20, -29, 25, 1], ![12, -21, 30, 1],
          ![19, -13, 33, 1], ![17, -21, 30, 1], ![36, -38, 16, 2], ![19, -23, 29, 1],
          ![58, -29, 0, 29], ![10, -12, 34, 2], ![15, -3, 36, 3], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Witnesses :
    Fin 11 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block010Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046_checked :
    ∀ b : Fin 11,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Block010_checked

/-- The checked finite certificate for representative 046. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative046_checked

/-- Escalation code for representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 9)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 0, 1], ![4, -2, 0, 2], ![6, -2, 1, 1], ![6, -3, 0, 3], ![4, -5, -3, 1],
          ![7, -2, 3, 1], ![8, -4, 0, 4], ![2, -1, 5, 1], ![4, -4, 4, 1], ![12, -4, 2, 2],
          ![8, 0, 5, 1], ![4, -2, 6, 1], ![7, -6, 4, 1], ![4, 0, 7, 1], ![12, -6, 0, 6],
          ![10, -5, 5, 1], ![2, 1, 8, 1], ![8, -10, -6, 2], ![5, -1, 8, 1],
          ![14, -7, 0, 7], ![6, -7, 6, 1], ![18, -6, 3, 3], ![14, -4, 6, 2],
          ![10, -9, 5, 1], ![8, 1, 9, 1], ![16, -8, 0, 8], ![4, -4, 9, 1], ![9, -6, 8, 1],
          ![4, -5, 9, 1], ![3, -3, 10, 1], ![4, -2, 10, 2], ![5, -4, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -9, 0, 9], ![8, -8, 8, 2], ![7, -9, 8, 1], ![10, -9, 8, 1], ![7, -6, 10, 1],
          ![14, -10, 7, 1], ![24, -8, 4, 4], ![12, -15, -9, 3], ![8, -5, 11, 1],
          ![16, 0, 10, 2], ![4, 4, 13, 1], ![14, -15, 4, 1], ![6, -7, 11, 1],
          ![9, -7, 11, 1], ![8, -4, 12, 2], ![12, -9, 10, 1], ![22, -11, 0, 11],
          ![14, -12, 8, 2], ![21, -6, 9, 3], ![13, -10, 10, 1], ![3, -2, 14, 1],
          ![9, -15, 7, 1], ![8, 0, 14, 2], ![2, 1, 15, 1], ![4, -4, 14, 1],
          ![24, -12, 0, 12], ![9, -11, 11, 1], ![17, -14, 8, 1], ![8, -13, 10, 1],
          ![3, -3, 15, 1], ![20, -10, 10, 2], ![8, -3, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 16, 1], ![4, 2, 16, 2], ![5, -5, 15, 1], ![26, -13, 0, 13], ![6, -3, 15, 3],
          ![7, -6, 15, 1], ![16, -20, -12, 4], ![8, -9, 14, 1], ![10, -11, 13, 1],
          ![10, -2, 16, 2], ![5, -5, 16, 1], ![12, -12, 12, 3], ![10, -15, 11, 1],
          ![12, -12, 13, 1], ![28, -14, 0, 14], ![10, -6, 16, 1], ![6, -7, 16, 1],
          ![12, -14, 12, 2], ![7, 1, 18, 1], ![8, -12, 14, 1], ![3, -2, 18, 1],
          ![10, -14, 13, 1], ![36, -12, 6, 6], ![19, -10, 14, 1], ![14, -17, 11, 1],
          ![28, -8, 12, 4], ![4, 0, 19, 1], ![8, -10, 16, 1], ![10, -10, 16, 1],
          ![24, 0, 15, 3], ![20, -18, 10, 2], ![14, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -13, 15, 1], ![16, 2, 18, 2], ![9, -15, 14, 1], ![14, -11, 16, 1],
          ![9, -12, 16, 1], ![10, -14, 15, 1], ![32, -16, 0, 16], ![14, -12, 16, 1],
          ![12, -6, 18, 3], ![8, -8, 18, 2], ![19, -15, 14, 1], ![8, -3, 20, 1],
          ![8, -7, 19, 1], ![15, -15, 15, 1], ![18, -12, 16, 2], ![21, -18, 12, 3],
          ![8, -5, 20, 1], ![8, -10, 18, 2], ![9, -11, 18, 1], ![34, -17, 0, 17],
          ![20, -15, 15, 1], ![42, -14, 7, 7], ![6, -6, 20, 2], ![22, -24, 8, 1],
          ![12, -12, 18, 1], ![8, -4, 20, 4], ![12, 0, 21, 3], ![15, -16, 16, 1],
          ![10, -5, 21, 1], ![7, -9, 20, 1], ![10, -8, 20, 2], ![18, -12, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -7, 21, 1], ![36, -18, 0, 18], ![12, -12, 19, 1], ![20, -5, 20, 1],
          ![15, -14, 18, 1], ![17, -19, 15, 1], ![16, -16, 16, 4], ![15, -10, 20, 1],
          ![12, -11, 20, 1], ![14, -18, 16, 2], ![15, -20, 15, 1], ![20, -14, 18, 1],
          ![30, -15, 15, 3], ![10, -10, 21, 1], ![20, -18, 16, 2], ![22, -14, 18, 1],
          ![38, -19, 0, 19], ![14, -12, 20, 2], ![13, -13, 20, 1], ![6, 3, 24, 3],
          ![7, -2, 24, 1], ![10, -6, 23, 1], ![28, -20, 14, 2], ![8, -7, 23, 1],
          ![9, -10, 22, 1], ![48, -16, 8, 8], ![15, -21, 16, 1], ![10, -15, 20, 1],
          ![14, -10, 22, 1], ![13, -17, 19, 1], ![24, -30, -18, 6], ![12, -19, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -9, 23, 1], ![16, -10, 22, 2], ![17, -19, 18, 1], ![8, -7, 24, 1],
          ![19, -22, 16, 1], ![15, -3, 24, 3], ![32, 0, 20, 4], ![5, 0, 26, 1],
          ![22, -17, 19, 1], ![8, 8, 26, 2], ![13, -19, 19, 1], ![8, -9, 24, 1],
          ![14, -11, 23, 1], ![8, -12, 23, 1], ![28, -30, 8, 2], ![26, -22, 16, 1],
          ![42, -21, 0, 21], ![12, -14, 22, 2], ![9, -15, 22, 1], ![22, -9, 23, 1],
          ![14, -17, 21, 1], ![19, -20, 19, 1], ![18, -14, 22, 2], ![18, -21, 18, 3],
          ![12, -21, 19, 1], ![16, -8, 24, 4], ![17, -21, 19, 1], ![12, -12, 24, 1],
          ![13, -20, 20, 1], ![10, -10, 25, 1], ![24, -18, 20, 2], ![18, -20, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -21, 19, 1], ![44, -22, 0, 22], ![54, -18, 9, 9], ![12, -21, 20, 1],
          ![24, -15, 22, 1], ![17, -21, 20, 1], ![28, -24, 16, 4], ![14, -14, 24, 1],
          ![20, -24, 18, 1], ![42, -12, 18, 6], ![27, -21, 19, 1], ![12, -17, 23, 1],
          ![8, -13, 25, 1], ![20, -20, 21, 1], ![26, -20, 20, 2], ![14, -21, 21, 1],
          ![18, -17, 23, 1], ![6, -4, 28, 2], ![10, -14, 25, 1], ![46, -23, 0, 23],
          ![30, -27, 15, 3], ![15, -14, 25, 1], ![18, -30, 14, 2], ![28, -35, -21, 7],
          ![10, -15, 25, 1], ![16, 0, 28, 4], ![15, -19, 23, 1], ![24, 3, 27, 3],
          ![17, -24, 20, 1], ![28, -20, 21, 1], ![4, 2, 30, 2], ![20, -19, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -20, 22, 1], ![8, -8, 28, 2], ![7, -6, 29, 1], ![12, -9, 28, 1],
          ![19, -6, 28, 1], ![23, -17, 24, 1], ![48, -24, 0, 24], ![8, -3, 30, 1],
          ![14, -21, 23, 1], ![18, -22, 22, 2], ![17, -27, 19, 1], ![10, -11, 28, 1],
          ![10, -16, 26, 1], ![12, -12, 27, 3], ![34, -28, 16, 2], ![8, -9, 29, 1],
          ![8, -12, 28, 1], ![16, -26, 20, 2], ![18, -22, 23, 1], ![12, -19, 25, 1],
          ![14, -17, 26, 1], ![25, -21, 23, 1], ![6, -6, 30, 2], ![17, -12, 28, 1],
          ![27, -18, 24, 3], ![40, -20, 20, 4], ![19, -26, 21, 1], ![12, -11, 29, 1],
          ![10, -14, 28, 1], ![19, -29, 19, 1], ![16, -6, 30, 2], ![12, -15, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -24, 20, 1], ![6, 0, 32, 2], ![10, -6, 31, 1], ![8, -10, 30, 1],
          ![10, -10, 30, 1], ![23, -20, 25, 1], ![8, 4, 32, 4], ![26, -17, 26, 1],
          ![24, -27, 21, 1], ![10, -10, 30, 2], ![9, -9, 30, 3], ![15, -16, 28, 1],
          ![18, -20, 26, 1], ![14, -14, 29, 1], ![52, -26, 0, 26], ![18, -24, 24, 1],
          ![12, -17, 28, 1], ![12, -6, 30, 6], ![49, -14, 21, 7], ![14, -15, 29, 1],
          ![8, -13, 30, 1], ![15, 4, 33, 1], ![14, -12, 30, 2], ![25, -20, 26, 1],
          ![25, -30, 20, 1], ![32, -40, -24, 8], ![35, -26, 21, 1], ![12, -14, 30, 1],
          ![15, -12, 30, 3], ![15, -11, 31, 1], ![16, -18, 28, 2], ![12, -17, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -26, 24, 1], ![20, -22, 26, 2], ![66, -22, 11, 11], ![54, -27, 0, 27],
          ![18, -17, 29, 1], ![30, -26, 23, 1], ![20, -4, 32, 4], ![20, -25, 25, 1],
          ![12, -16, 30, 1], ![10, -10, 32, 2], ![27, -24, 25, 1], ![24, -5, 32, 1],
          ![17, -16, 30, 1], ![30, -30, 21, 1], ![24, -24, 24, 6], ![10, -9, 33, 1],
          ![20, -29, 23, 1], ![20, -30, 22, 2], ![13, -15, 31, 1], ![20, -21, 28, 1],
          ![18, -25, 26, 1], ![21, -27, 24, 3], ![24, -24, 26, 2], ![18, -15, 31, 1],
          ![17, -22, 28, 1], ![56, -28, 0, 28], ![15, -16, 31, 1], ![24, -19, 29, 1],
          ![15, -26, 26, 1], ![19, -29, 24, 1], ![20, -12, 32, 2], ![23, -22, 28, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -27, 24, 3], ![12, -14, 32, 2], ![24, -20, 29, 1], ![14, -15, 32, 1],
          ![20, -19, 30, 1], ![19, -17, 31, 1], ![24, -28, 24, 4], ![21, -18, 30, 3],
          ![15, -24, 28, 1], ![14, 2, 36, 2], ![7, -11, 34, 1], ![20, -24, 28, 1],
          ![20, -29, 25, 1], ![22, -22, 29, 1], ![16, -24, 28, 2], ![26, -27, 26, 1],
          ![58, -29, 0, 29], ![6, -4, 36, 2], ![42, -30, 21, 3], ![22, -31, 24, 1],
          ![25, -20, 30, 1], ![18, -30, 25, 1], ![20, -28, 26, 2], ![17, -12, 34, 1],
          ![6, -7, 36, 1], ![72, -24, 12, 12], ![19, -24, 29, 1], ![28, -20, 30, 1],
          ![19, -26, 28, 1], ![27, -12, 33, 1], ![38, -20, 28, 2], ![14, -14, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -9, 35, 1], ![28, -34, 22, 2], ![19, -21, 31, 1], ![20, -21, 31, 1],
          ![36, -45, -27, 9], ![22, -34, 23, 1], ![56, -16, 24, 8], ![14, -20, 32, 1],
          ![15, -24, 30, 1], ![8, 0, 38, 2], ![19, -22, 31, 1], ![24, -15, 33, 3],
          ![22, -17, 33, 1], ![25, -9, 35, 1], ![16, -20, 32, 2], ![17, -16, 34, 1],
          ![12, -19, 33, 1], ![20, -20, 32, 2], ![15, -14, 35, 1], ![24, -20, 32, 1],
          ![14, -7, 35, 7], ![26, -22, 31, 1], ![48, 0, 30, 6], ![18, -17, 34, 1],
          ![22, -27, 29, 1], ![40, -36, 20, 4], ![29, -31, 26, 1], ![17, -26, 30, 1],
          ![18, -15, 35, 1], ![12, 12, 39, 3], ![28, -28, 28, 2], ![22, -26, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![62, -31, 0, 31], ![16, -26, 30, 2], ![15, -25, 31, 1], ![18, -25, 31, 1],
          ![29, -32, 26, 1], ![23, -15, 35, 1], ![32, 4, 36, 4], ![27, -26, 30, 1],
          ![42, -45, 12, 3], ![18, -30, 28, 2], ![25, -15, 35, 1], ![32, -27, 29, 1],
          ![24, -21, 33, 1], ![19, -26, 31, 1], ![28, -22, 32, 2], ![18, -21, 33, 3],
          ![34, -35, 24, 1], ![18, -24, 32, 2], ![23, -22, 33, 1], ![14, -25, 32, 1],
          ![12, -19, 35, 1], ![78, -26, 13, 13], ![20, -28, 30, 2], ![14, -11, 38, 1],
          ![14, -17, 36, 1], ![64, -32, 0, 32], ![27, -21, 33, 3], ![28, -28, 28, 7],
          ![22, -29, 30, 1], ![15, -20, 35, 1], ![28, -24, 32, 2], ![26, -27, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -31, 29, 1], ![24, -12, 36, 6], ![20, -20, 35, 1], ![12, -6, 40, 1],
          ![18, -30, 30, 1], ![29, -27, 31, 1], ![16, -16, 36, 4], ![10, -14, 38, 1],
          ![12, -14, 38, 1], ![38, -30, 28, 2], ![27, -24, 33, 1], ![26, -17, 36, 1],
          ![36, -27, 30, 3], ![8, -12, 39, 1], ![16, -6, 40, 2], ![13, -20, 36, 1],
          ![15, -20, 36, 1], ![16, -14, 38, 2], ![28, -32, 29, 1], ![66, -33, 0, 33],
          ![42, -47, 14, 1], ![18, -30, 31, 1], ![30, -30, 30, 2], ![14, -25, 34, 1],
          ![14, -21, 36, 1], ![36, -24, 32, 4], ![32, -32, 29, 1], ![35, -36, 26, 1],
          ![38, -19, 34, 1], ![14, -14, 39, 1], ![42, -36, 24, 6], ![24, -25, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -41, 23, 1], ![16, -10, 40, 2], ![9, -15, 39, 1], ![24, -21, 36, 1],
          ![19, -22, 36, 1], ![63, -18, 27, 9], ![16, -20, 36, 4], ![19, -30, 32, 1],
          ![8, -13, 40, 1], ![18, -22, 36, 2], ![15, -25, 35, 1], ![18, -25, 35, 1],
          ![18, -27, 34, 1], ![34, -26, 33, 1], ![68, -34, 0, 34], ![20, -29, 33, 1],
          ![39, -30, 30, 3], ![40, -30, 30, 2], ![13, -17, 39, 1], ![29, -30, 32, 1],
          ![20, -19, 38, 1], ![17, -17, 39, 1], ![84, -28, 14, 14], ![9, -6, 42, 3],
          ![4, 0, 44, 1], ![12, -12, 40, 4], ![31, -32, 31, 1], ![23, -40, 26, 1],
          ![30, -34, 30, 1], ![15, -25, 36, 1], ![44, -48, 16, 2], ![14, -21, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -25, 36, 1], ![24, -24, 36, 2], ![27, -45, 21, 3], ![38, -27, 33, 1],
          ![20, -21, 38, 1], ![33, -27, 34, 1], ![16, -8, 40, 8], ![15, -26, 36, 1],
          ![13, -22, 38, 1], ![24, 0, 42, 6], ![32, -44, 23, 1], ![10, -15, 41, 1],
          ![19, -30, 34, 1], ![23, -28, 35, 1], ![30, -32, 32, 2], ![22, -22, 38, 1],
          ![24, -30, 34, 1], ![20, -10, 42, 2], ![23, -32, 33, 1], ![12, -21, 39, 1],
          ![6, 3, 45, 3], ![17, -21, 39, 1], ![14, -18, 40, 2], ![26, -42, 26, 1],
          ![24, -27, 36, 1], ![20, -16, 40, 4], ![25, -29, 35, 1], ![12, -12, 42, 3],
          ![17, -24, 38, 1], ![56, 0, 35, 7], ![36, -24, 36, 2], ![13, -20, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -20, 40, 1], ![12, -14, 42, 2], ![23, -30, 35, 1], ![24, -35, 32, 1],
          ![22, -32, 34, 1], ![23, -22, 39, 1], ![72, -36, 0, 36], ![20, -11, 43, 1],
          ![12, -21, 40, 1], ![24, -24, 38, 2], ![17, -31, 35, 1], ![28, -32, 34, 1],
          ![22, -31, 35, 1], ![27, -33, 33, 3], ![40, -10, 40, 2], ![15, -26, 38, 1],
          ![22, -21, 40, 1], ![30, -28, 36, 2], ![19, -24, 39, 1], ![20, -30, 36, 1],
          ![44, -55, -33, 11], ![15, -20, 41, 1], ![34, -38, 30, 2], ![30, -39, 30, 1],
          ![51, -42, 24, 3], ![32, -32, 32, 8], ![17, -27, 38, 1], ![40, -26, 36, 1],
          ![23, -34, 34, 1], ![22, -14, 43, 1], ![30, -20, 40, 2], ![24, -39, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -26, 38, 1], ![24, -22, 40, 2], ![24, -36, 33, 1], ![74, -37, 0, 37],
          ![30, -40, 30, 1], ![27, -27, 38, 1], ![28, -36, 32, 4], ![28, -27, 38, 1],
          ![20, -24, 40, 1], ![30, -40, 30, 2], ![9, -9, 45, 3], ![18, -17, 43, 1],
          ![18, -14, 44, 1], ![29, -9, 44, 1], ![40, -28, 36, 2], ![18, -27, 39, 1],
          ![18, -25, 40, 1], ![60, -30, 30, 6], ![9, -5, 47, 1], ![27, -24, 40, 1],
          ![22, -36, 34, 1], ![23, -25, 40, 1], ![20, -20, 42, 2], ![12, -19, 43, 1],
          ![28, -14, 42, 7], ![40, -36, 32, 4], ![17, -19, 43, 1], ![42, -21, 39, 1],
          ![24, -9, 45, 3], ![13, -17, 44, 1], ![44, -28, 36, 2], ![30, -29, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -36, 34, 1], ![76, -38, 0, 38], ![31, -22, 41, 1], ![9, 0, 48, 3],
          ![30, -35, 35, 1], ![19, -29, 39, 1], ![28, -24, 40, 4], ![20, -31, 38, 1],
          ![22, -39, 33, 1], ![26, -26, 40, 2], ![15, -21, 43, 1], ![48, -42, 28, 1],
          ![32, -37, 34, 1], ![19, -21, 43, 1], ![12, 6, 48, 6], ![18, -28, 40, 1],
          ![28, -29, 39, 1], ![14, -4, 48, 2], ![29, -31, 38, 1], ![23, -28, 40, 1],
          ![22, -32, 38, 1], ![15, -15, 45, 3], ![20, -12, 46, 2], ![14, -20, 44, 1],
          ![30, -35, 36, 1], ![56, -40, 28, 4], ![17, -29, 40, 1], ![20, -29, 40, 1],
          ![24, -39, 34, 1], ![15, -15, 46, 1], ![16, -14, 46, 2], ![49, -42, 28, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![78, -39, 0, 39], ![18, -20, 44, 2], ![17, -21, 44, 1], ![26, -27, 41, 1],
          ![14, -16, 46, 1], ![15, -9, 48, 1], ![96, -32, 16, 16], ![18, -9, 45, 9],
          ![22, -21, 44, 1], ![30, -42, 32, 2], ![23, -32, 39, 1], ![20, -34, 38, 1],
          ![22, -34, 38, 1], ![34, -26, 41, 1], ![20, -30, 40, 2], ![22, -39, 35, 1],
          ![28, -30, 40, 1], ![28, -20, 44, 2], ![21, -18, 45, 3], ![22, -31, 40, 1],
          ![30, -30, 40, 1], ![27, -24, 43, 1], ![26, -34, 38, 2], ![12, -21, 45, 1],
          ![34, -37, 36, 1], ![48, -60, -36, 12], ![19, -15, 47, 1], ![33, -30, 40, 1],
          ![18, -12, 48, 1], ![19, -26, 43, 1], ![24, -38, 36, 2], ![18, -24, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -24, 44, 1], ![20, -18, 46, 2], ![23, -34, 39, 1], ![32, -31, 40, 1],
          ![24, -27, 42, 3], ![39, -37, 36, 1], ![32, -20, 44, 4], ![18, -27, 43, 1],
          ![14, -25, 44, 1], ![34, -38, 36, 2], ![19, -25, 44, 1], ![30, -33, 39, 3],
          ![29, -36, 38, 1], ![19, -35, 39, 1], ![16, -14, 48, 2], ![14, -21, 46, 1],
          ![24, -25, 44, 1], ![38, -44, 32, 2], ![27, -27, 43, 1], ![17, -26, 44, 1],
          ![20, -21, 46, 1], ![15, -24, 45, 1], ![30, -6, 48, 6], ![22, -34, 40, 1],
          ![35, -36, 38, 1], ![64, 0, 40, 8], ![28, 0, 49, 7], ![12, -17, 48, 1],
          ![19, -22, 46, 1], ![15, -15, 48, 3], ![10, 0, 52, 2], ![27, -26, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![82, -41, 0, 41], ![44, -34, 38, 2], ![19, -20, 47, 1], ![20, -35, 40, 1],
          ![42, -42, 34, 1], ![77, -22, 33, 11], ![16, 16, 52, 4], ![26, -22, 46, 1],
          ![36, -36, 36, 9], ![26, -38, 38, 2], ![24, -20, 47, 1], ![28, -27, 44, 1],
          ![35, -34, 40, 1], ![35, -41, 36, 1], ![16, -18, 48, 2], ![30, -45, 33, 3],
          ![12, 1, 53, 1], ![28, -22, 46, 2], ![27, -17, 48, 1], ![20, -19, 48, 1],
          ![12, -17, 49, 1], ![102, -34, 17, 17], ![16, -24, 46, 2], ![32, -39, 38, 1],
          ![33, -50, 30, 1], ![56, -60, 16, 4], ![36, -36, 39, 3], ![40, -34, 40, 1],
          ![10, -15, 50, 1], ![13, -15, 50, 1], ![52, -44, 32, 2], ![22, -17, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -21, 48, 1], ![84, -42, 0, 42], ![29, -29, 44, 1], ![30, -35, 41, 1],
          ![19, -26, 46, 1], ![23, -28, 45, 1], ![24, -28, 44, 4], ![28, -39, 39, 1],
          ![28, -45, 35, 1], ![18, -30, 44, 2], ![28, -32, 43, 1], ![17, -22, 48, 1],
          ![30, -18, 48, 3], ![28, -28, 45, 1], ![44, -18, 46, 2], ![22, -29, 45, 1],
          ![14, -25, 47, 1], ![28, -34, 42, 2], ![19, -25, 47, 1], ![18, -21, 48, 3],
          ![24, -27, 46, 1], ![37, -17, 48, 1], ![38, -40, 38, 2], ![26, -37, 41, 1],
          ![24, -25, 47, 1], ![36, -28, 44, 4], ![35, -36, 41, 1], ![23, -32, 44, 1],
          ![30, -29, 45, 1], ![29, -27, 46, 1], ![36, -42, 36, 6], ![17, -24, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -32, 44, 1], ![24, -42, 38, 2], ![27, -41, 39, 1], ![86, -43, 0, 43],
          ![22, -24, 48, 1], ![21, 3, 54, 3], ![32, -16, 48, 8], ![52, -65, -39, 13],
          ![23, -40, 40, 1], ![34, -42, 38, 2], ![22, -22, 49, 1], ![28, -40, 40, 1],
          ![18, -20, 50, 1], ![19, -17, 51, 1], ![24, -24, 48, 2], ![44, -31, 43, 1],
          ![24, -36, 42, 3], ![26, -40, 40, 2], ![37, -41, 39, 1], ![23, -20, 50, 1],
          ![15, -26, 48, 1], ![20, -36, 43, 1], ![20, -20, 50, 2], ![9, -6, 54, 3],
          ![27, -44, 38, 1], ![48, -36, 40, 4], ![19, -24, 49, 1], ![24, -26, 48, 1],
          ![70, -35, 35, 7], ![19, -31, 46, 1], ![36, -40, 40, 2], ![30, -30, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -27, 48, 1], ![44, -42, 38, 2], ![30, -42, 39, 3], ![22, -37, 43, 1],
          ![30, -20, 50, 1], ![15, -14, 53, 1], ![88, -44, 0, 44], ![30, -26, 48, 1],
          ![28, -37, 43, 1], ![108, -36, 18, 18], ![19, -30, 47, 1], ![52, -27, 44, 1],
          ![35, -30, 46, 1], ![15, -21, 51, 1], ![24, -42, 40, 2], ![26, -32, 46, 1],
          ![72, -36, 34, 1], ![48, -30, 44, 2], ![22, -26, 49, 1], ![10, -9, 55, 1],
          ![57, -30, 42, 3], ![30, -34, 45, 1], ![34, -42, 40, 2], ![22, -24, 50, 1],
          ![20, -35, 45, 1], ![56, -48, 32, 8], ![19, -22, 51, 1], ![42, -51, 33, 3],
          ![25, -24, 50, 1], ![25, -29, 48, 1], ![28, -28, 48, 2], ![22, -39, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -37, 44, 1], ![40, -48, 36, 2], ![27, -39, 43, 1], ![14, 7, 56, 7],
          ![25, -44, 40, 1], ![26, -22, 51, 1], ![84, -24, 36, 12], ![30, -44, 40, 1],
          ![17, -26, 50, 1], ![54, -42, 38, 2], ![27, -36, 45, 1], ![32, -29, 48, 1],
          ![22, -26, 50, 1], ![12, 0, 57, 3], ![24, -34, 46, 2], ![50, -44, 38, 1],
          ![20, -31, 48, 1], ![16, -26, 50, 2], ![23, -35, 46, 1], ![24, -31, 48, 1],
          ![27, -26, 50, 1], ![27, -9, 55, 1], ![40, -40, 42, 2], ![28, -35, 46, 1],
          ![24, -30, 48, 3], ![52, -40, 40, 4], ![33, -45, 40, 1], ![28, -39, 44, 1],
          ![18, -32, 48, 1], ![19, -30, 49, 1], ![28, -42, 42, 2], ![30, -30, 48, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 46, 1], ![36, -34, 46, 2], ![15, -26, 51, 1], ![23, -28, 50, 1],
          ![27, -46, 40, 1], ![35, -35, 46, 1], ![12, -8, 56, 4], ![30, -36, 46, 1],
          ![34, -41, 43, 1], ![20, -28, 50, 2], ![72, 0, 45, 9], ![22, -31, 49, 1],
          ![20, -29, 50, 1], ![27, -42, 43, 1], ![92, -46, 0, 46], ![26, -37, 46, 1],
          ![22, -39, 45, 1], ![60, -54, 30, 6], ![29, -35, 47, 1], ![42, -27, 49, 1],
          ![24, -27, 51, 1], ![23, -22, 53, 1], ![30, -28, 50, 2], ![18, -30, 50, 1],
          ![20, -30, 50, 1], ![36, -60, 28, 4], ![38, -38, 45, 1], ![32, -31, 49, 1],
          ![42, -42, 42, 3], ![27, -32, 49, 1], ![56, -70, -42, 14], ![32, -29, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -20, 54, 1], ![20, -30, 50, 2], ![114, -38, 19, 19], ![24, -39, 45, 3],
          ![23, -42, 44, 1], ![20, -24, 53, 1], ![32, 0, 56, 8], ![14, -16, 56, 1],
          ![13, -22, 54, 1], ![30, -38, 46, 2], ![39, -35, 47, 1], ![32, -42, 44, 1],
          ![35, -34, 48, 1], ![35, -40, 45, 1], ![48, 6, 54, 6], ![22, -22, 54, 1],
          ![14, -17, 56, 1], ![34, -48, 40, 2], ![18, -30, 51, 1], ![94, -47, 0, 47],
          ![25, -36, 48, 1], ![27, -45, 42, 3], ![56, -40, 42, 2], ![38, -42, 44, 1],
          ![23, -40, 46, 1], ![8, 4, 60, 4], ![19, -26, 53, 1], ![28, -40, 46, 1],
          ![38, -30, 50, 1], ![32, -24, 53, 1], ![40, -38, 46, 2], ![20, -31, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -33, 48, 3], ![48, -40, 44, 2], ![32, -56, 35, 1], ![24, -44, 44, 1],
          ![17, -12, 58, 1], ![35, -7, 56, 7], ![16, -16, 56, 4], ![27, -36, 48, 3],
          ![22, -27, 53, 1], ![14, -12, 58, 2], ![29, -31, 51, 1], ![20, -34, 50, 1],
          ![22, -34, 50, 1], ![33, -37, 48, 1], ![24, -18, 56, 2], ![18, -20, 56, 1],
          ![34, -35, 49, 1], ![38, -12, 56, 2], ![30, -42, 45, 3], ![24, -45, 44, 1],
          ![38, -44, 44, 1], ![29, -45, 44, 1], ![46, -34, 48, 2], ![22, -11, 55, 11],
          ![20, -14, 58, 1], ![96, -48, 0, 48], ![23, -35, 50, 1], ![20, -21, 56, 1],
          ![31, -42, 46, 1], ![27, -44, 45, 1], ![16, -6, 60, 2], ![22, -29, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -54, 38, 1], ![28, -42, 46, 2], ![32, -44, 45, 1], ![30, -39, 48, 1],
          ![42, -36, 48, 3], ![15, -25, 55, 1], ![36, -44, 44, 4], ![22, -36, 50, 1],
          ![20, -25, 55, 1], ![34, -54, 38, 2], ![39, -40, 47, 1], ![36, -18, 54, 9],
          ![30, -29, 53, 1], ![35, -35, 50, 1], ![20, -22, 56, 2], ![30, -45, 45, 1],
          ![37, -46, 44, 1], ![20, -32, 52, 2], ![91, -26, 39, 13], ![32, -36, 50, 1],
          ![20, -35, 51, 1], ![23, -35, 51, 1], ![24, -24, 54, 6], ![32, -27, 54, 1],
          ![24, -39, 49, 1], ![68, -56, 32, 4], ![33, -27, 54, 1], ![24, -41, 48, 1],
          ![12, -19, 58, 1], ![57, -45, 42, 3], ![16, -18, 58, 2], ![37, -36, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![98, -49, 0, 49], ![16, -24, 56, 2], ![20, -36, 51, 1], ![18, -25, 56, 1],
          ![23, -38, 50, 1], ![23, -32, 53, 1], ![32, -52, 40, 4], ![28, -45, 46, 1],
          ![24, -9, 60, 3], ![36, -44, 46, 2], ![27, -32, 53, 1], ![18, -17, 59, 1],
          ![27, -42, 48, 1], ![23, -28, 55, 1], ![24, -38, 50, 2], ![24, -21, 57, 3],
          ![20, -26, 56, 1], ![28, -34, 52, 2], ![17, -31, 54, 1], ![26, -37, 51, 1],
          ![22, -31, 54, 1], ![17, -29, 55, 1], ![50, -42, 46, 2], ![40, -35, 51, 1],
          ![22, -29, 55, 1], ![12, -12, 60, 4], ![45, -45, 45, 3], ![13, -22, 58, 1],
          ![32, -39, 50, 1], ![27, -17, 59, 1], ![34, -24, 56, 2], ![18, -32, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -45, 47, 1], ![54, -36, 48, 6], ![18, -30, 55, 1], ![26, -27, 56, 1],
          ![32, -31, 54, 1], ![23, -42, 49, 1], ![80, -40, 40, 8], ![42, -49, 42, 7],
          ![28, -32, 54, 1], ![38, -52, 42, 2], ![31, -47, 46, 1], ![27, -44, 48, 1],
          ![63, -54, 36, 9], ![39, -37, 51, 1], ![24, -22, 58, 2], ![40, -39, 50, 1],
          ![32, -44, 48, 1], ![20, -28, 56, 2], ![39, -45, 47, 1], ![24, -15, 60, 3],
          ![39, -50, 44, 1], ![49, -41, 48, 1], ![38, -58, 38, 2], ![22, -24, 58, 1],
          ![44, -44, 44, 11], ![32, -12, 60, 4], ![20, -36, 53, 1], ![32, -51, 44, 1],
          ![23, -34, 54, 1], ![23, -40, 51, 1], ![24, -30, 54, 6], ![18, -30, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -30, 56, 1], ![70, -48, 40, 2], ![30, -50, 45, 1], ![29, -34, 54, 1],
          ![14, -17, 61, 1], ![27, -33, 54, 3], ![12, 0, 64, 4], ![30, -24, 58, 1],
          ![20, -20, 60, 1], ![20, -12, 62, 2], ![27, -22, 59, 1], ![25, -46, 48, 1],
          ![10, -11, 63, 1], ![25, -41, 51, 1], ![16, -20, 60, 2], ![45, -44, 48, 1],
          ![102, -51, 0, 51], ![20, -20, 60, 2], ![19, -24, 59, 1], ![43, -32, 54, 1],
          ![32, -37, 53, 1], ![17, -27, 58, 1], ![46, -40, 50, 2], ![60, -45, 45, 3],
          ![34, -41, 51, 1], ![16, 8, 64, 8], ![23, -27, 58, 1], ![27, -36, 54, 1],
          ![30, -50, 46, 1], ![19, -30, 57, 1], ![52, -34, 52, 2], ![26, -32, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -47, 48, 1], ![48, -54, 42, 2], ![126, -42, 21, 21], ![32, -36, 54, 1],
          ![30, -44, 50, 1], ![10, -14, 63, 1], ![20, -20, 60, 4], ![34, -26, 58, 1],
          ![31, -32, 56, 1], ![18, -18, 60, 6], ![44, -36, 53, 1], ![35, -44, 50, 1],
          ![28, -35, 55, 1], ![35, -34, 55, 1], ![30, -32, 56, 2], ![20, -29, 58, 1],
          ![32, -39, 53, 1], ![36, -40, 52, 2], ![39, -42, 51, 1], ![42, -47, 48, 1],
          ![66, -72, 24, 3], ![33, -35, 55, 1], ![28, -28, 58, 2], ![22, -27, 59, 1],
          ![28, -47, 49, 1], ![104, -52, 0, 52], ![15, -25, 60, 1], ![36, -36, 54, 3],
          ![42, -44, 50, 1], ![22, -6, 65, 1], ![36, -48, 48, 2], ![38, -37, 54, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -49, 48, 1], ![24, -34, 56, 2], ![39, -50, 47, 1], ![20, -35, 56, 1],
          ![24, -39, 54, 1], ![35, -49, 48, 1], ![24, -12, 60, 12], ![28, -39, 54, 1],
          ![64, -41, 48, 1], ![98, -28, 42, 14], ![30, -54, 45, 1], ![50, -41, 51, 1],
          ![24, -31, 58, 1], ![36, 0, 63, 9], ![28, -30, 58, 2], ![42, -27, 58, 1],
          ![30, -45, 51, 1], ![16, -26, 60, 2], ![23, -38, 55, 1], ![24, -40, 54, 1],
          ![25, -36, 56, 1], ![23, -42, 53, 1], ![30, 8, 66, 2], ![22, -32, 58, 1],
          ![45, -48, 48, 3], ![28, -24, 60, 4], ![19, -30, 59, 1], ![42, -57, 43, 1],
          ![20, -25, 61, 1], ![39, -39, 54, 1], ![50, -40, 52, 2], ![30, -15, 63, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -35, 56, 1], ![50, -60, 40, 2], ![25, -39, 55, 1], ![106, -53, 0, 53],
          ![42, -29, 58, 1], ![15, -26, 61, 1], ![64, -80, -48, 16], ![30, -39, 55, 1],
          ![38, -25, 60, 1], ![70, -52, 42, 2], ![21, -27, 60, 3], ![28, -28, 60, 1],
          ![44, -41, 53, 1], ![37, -57, 44, 1], ![24, -28, 60, 2], ![26, -47, 51, 1],
          ![34, -37, 56, 1], ![30, -24, 60, 6], ![31, -47, 51, 1], ![34, -35, 57, 1],
          ![27, -42, 54, 1], ![27, -29, 60, 1], ![30, -22, 62, 2], ![27, -34, 58, 1],
          ![24, -27, 61, 1], ![32, -36, 56, 4], ![43, -38, 55, 1], ![33, -42, 54, 1],
          ![54, -36, 54, 3], ![28, -32, 59, 1], ![24, -34, 58, 2], ![58, -53, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -41, 55, 1], ![34, -52, 48, 2], ![27, -41, 55, 1], ![18, -21, 63, 3],
          ![70, -63, 35, 7], ![32, -32, 59, 1], ![40, -44, 52, 4], ![30, -30, 60, 1],
          ![22, -31, 60, 1], ![132, -44, 22, 22], ![30, -14, 65, 1], ![33, -50, 50, 1],
          ![44, -47, 51, 1], ![15, -24, 63, 1], ![108, -54, 0, 54], ![25, -40, 56, 1],
          ![24, -36, 58, 1], ![36, -34, 58, 2], ![23, -34, 59, 1], ![24, -44, 54, 1],
          ![30, -40, 56, 1], ![36, -36, 57, 3], ![60, -52, 46, 2], ![30, -36, 58, 1],
          ![32, -31, 60, 1], ![40, -8, 64, 8], ![30, -46, 53, 1], ![32, -54, 48, 1],
          ![34, -44, 54, 1], ![27, -21, 64, 1], ![40, -50, 50, 2], ![34, -36, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![60, -15, 60, 3], ![24, -32, 60, 2], ![29, -41, 56, 1], ![30, -41, 56, 1],
          ![24, -45, 54, 1], ![15, -26, 63, 1], ![20, -20, 64, 4], ![45, -42, 54, 3],
          ![48, -59, 44, 1], ![54, -48, 50, 2], ![35, -50, 51, 1], ![56, 7, 63, 7],
          ![34, -45, 54, 1], ![24, -40, 57, 1], ![48, -10, 64, 2], ![26, -42, 56, 1],
          ![20, -34, 60, 1], ![34, -32, 60, 2], ![51, -57, 45, 3], ![25, -34, 60, 1],
          ![31, -42, 56, 1], ![39, -41, 56, 1], ![60, -60, 42, 2], ![30, -51, 51, 1],
          ![40, -41, 56, 1], ![48, -48, 48, 12], ![32, -36, 59, 1], ![20, -11, 68, 1],
          ![22, -39, 58, 1], ![23, -37, 59, 1], ![20, -18, 66, 2], ![28, -53, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![42, -47, 53, 1], ![40, -58, 46, 2], ![25, -45, 55, 1], ![28, -45, 55, 1],
          ![45, -30, 60, 3], ![39, -40, 57, 1], ![40, -60, 44, 4], ![28, -47, 54, 1],
          ![30, -35, 60, 1], ![26, -30, 62, 2], ![33, -37, 59, 1], ![36, -33, 60, 3],
          ![33, -24, 64, 1], ![35, -20, 65, 1], ![40, -42, 56, 2], ![32, -49, 53, 1],
          ![40, -31, 61, 1], ![36, -50, 52, 2], ![25, -29, 63, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Witnesses :
    Fin 39 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block038Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047_checked :
    ∀ b : Fin 39,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Block038_checked

/-- The checked finite certificate for representative 047. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative047_checked

/-- Escalation code for representative 048. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 10)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 048. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 0, 1], ![4, -2, 0, 2], ![4, -3, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 048. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Block000_checked

/-- The checked finite certificate for representative 048. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative048_checked

/-- Escalation code for representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 11)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 0, 1], ![4, -2, 0, 2], ![3, -3, 1, 1], ![6, -3, 0, 3], ![6, -3, 2, 1],
          ![7, -5, 1, 1], ![8, -4, 0, 4], ![6, -2, 4, 1], ![2, -1, 5, 1], ![6, -6, 2, 2],
          ![3, -3, 5, 1], ![10, -3, 4, 1], ![3, -2, 6, 1], ![3, -3, 6, 1],
          ![12, -6, 0, 6], ![6, -4, 6, 1], ![10, -5, 5, 1], ![12, -6, 4, 2],
          ![8, -2, 7, 1], ![14, -7, 0, 7], ![15, -10, 0, 1], ![9, -9, 3, 3],
          ![14, -10, 2, 2], ![6, -4, 8, 1], ![8, -8, 6, 1], ![16, -8, 0, 8],
          ![5, -3, 9, 1], ![3, 0, 10, 1], ![2, -1, 10, 1], ![10, -8, 7, 1],
          ![12, -4, 8, 2], ![11, -10, 6, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -9, 0, 9], ![4, -2, 10, 2], ![8, -10, 7, 1], ![6, -9, 8, 1], ![8, -5, 10, 1],
          ![6, -8, 9, 1], ![12, -12, 4, 4], ![18, -9, 6, 3], ![19, -12, 4, 1],
          ![6, -6, 10, 2], ![12, -14, 5, 1], ![8, -8, 10, 1], ![16, -7, 9, 1],
          ![21, -15, 1, 1], ![20, -6, 8, 2], ![10, -9, 10, 1], ![22, -11, 0, 11],
          ![6, -4, 12, 2], ![21, -15, 3, 3], ![5, 2, 14, 1], ![6, -9, 11, 1],
          ![7, -11, 10, 1], ![6, -6, 12, 2], ![6, -8, 12, 1], ![10, -13, 9, 1],
          ![24, -12, 0, 12], ![12, -10, 11, 1], ![7, -4, 14, 1], ![2, -1, 15, 1],
          ![12, -14, 9, 1], ![12, -8, 12, 2], ![10, -10, 12, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -4, 14, 1], ![20, -10, 10, 2], ![5, -4, 15, 1], ![26, -13, 0, 13],
          ![18, -6, 12, 3], ![11, -7, 14, 1], ![24, -12, 8, 4], ![10, -8, 14, 1],
          ![12, -12, 12, 1], ![16, -4, 14, 2], ![15, -15, 10, 1], ![6, -3, 15, 3],
          ![12, -9, 14, 1], ![7, -5, 16, 1], ![28, -14, 0, 14], ![18, -12, 12, 1],
          ![16, -13, 12, 1], ![30, -20, 0, 2], ![13, -8, 15, 1], ![8, -7, 16, 1],
          ![12, -9, 15, 1], ![8, -10, 15, 1], ![18, -18, 6, 6], ![12, -19, 9, 1],
          ![10, -5, 17, 1], ![28, -20, 4, 4], ![18, -8, 15, 1], ![12, -11, 15, 1],
          ![8, -7, 17, 1], ![9, -9, 15, 3], ![12, -8, 16, 2], ![10, -14, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -14, 14, 1], ![16, -16, 12, 2], ![25, -13, 12, 1], ![6, -3, 19, 1],
          ![13, -20, 10, 1], ![5, -4, 19, 1], ![32, -16, 0, 16], ![15, -18, 12, 1],
          ![30, -9, 12, 3], ![10, -6, 18, 2], ![13, -10, 17, 1], ![8, -13, 16, 1],
          ![6, -9, 18, 1], ![13, -13, 16, 1], ![6, 0, 20, 2], ![9, -6, 18, 3],
          ![7, -4, 20, 1], ![4, -2, 20, 2], ![6, -8, 19, 1], ![34, -17, 0, 17],
          ![16, -9, 18, 1], ![21, -21, 7, 7], ![20, -16, 14, 2], ![10, -9, 19, 1],
          ![16, -18, 14, 1], ![24, -8, 16, 4], ![9, -9, 18, 3], ![3, 0, 22, 1],
          ![12, -19, 14, 1], ![7, -5, 21, 1], ![22, -20, 12, 2], ![10, -15, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -13, 17, 1], ![36, -18, 0, 18], ![13, -17, 16, 1], ![12, -9, 20, 1],
          ![11, -14, 18, 1], ![17, -17, 16, 1], ![8, -4, 20, 4], ![12, -7, 21, 1],
          ![13, -18, 16, 1], ![16, -20, 14, 2], ![17, -9, 20, 1], ![6, -9, 21, 1],
          ![18, -12, 18, 3], ![11, -9, 21, 1], ![12, -18, 16, 2], ![8, -7, 22, 1],
          ![38, -19, 0, 19], ![16, -10, 20, 2], ![12, -10, 21, 1], ![30, -15, 15, 3],
          ![10, -8, 22, 1], ![13, -13, 20, 1], ![12, -16, 18, 2], ![17, -20, 16, 1],
          ![18, -25, 12, 1], ![24, -24, 8, 8], ![21, -18, 17, 1], ![8, -10, 22, 1],
          ![10, -10, 22, 1], ![21, -23, 14, 1], ![36, -18, 12, 6], ![10, -4, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -24, 14, 1], ![38, -24, 8, 2], ![11, -19, 18, 1], ![13, -22, 16, 1],
          ![16, -19, 18, 1], ![24, -6, 21, 3], ![12, -12, 20, 4], ![13, -12, 22, 1],
          ![20, -15, 20, 1], ![24, -28, 10, 2], ![11, -15, 21, 1], ![22, -27, 12, 1],
          ![10, -8, 24, 1], ![13, -22, 17, 1], ![16, -16, 20, 2], ![16, -13, 22, 1],
          ![42, -21, 0, 21], ![32, -14, 18, 2], ![3, -3, 26, 1], ![20, -19, 19, 1],
          ![8, -3, 26, 1], ![15, -23, 17, 1], ![42, -30, 2, 2], ![45, -30, 0, 3],
          ![12, -19, 20, 1], ![40, -12, 16, 4], ![17, -17, 21, 1], ![18, -17, 21, 1],
          ![18, -15, 22, 1], ![13, -18, 21, 1], ![20, -18, 20, 2], ![13, -20, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -20, 20, 1], ![44, -22, 0, 22], ![27, -27, 9, 9], ![10, -13, 24, 1],
          ![12, -7, 26, 1], ![7, -11, 25, 1], ![12, -8, 24, 4], ![12, -11, 25, 1],
          ![16, -13, 24, 1], ![42, -30, 6, 6], ![25, -15, 22, 1], ![16, -18, 22, 1],
          ![15, -14, 24, 1], ![17, -20, 21, 1], ![10, 4, 28, 2], ![11, -10, 26, 1],
          ![8, -13, 25, 1], ![12, -18, 22, 2], ![13, -13, 25, 1], ![46, -23, 0, 23],
          ![18, -12, 24, 3], ![28, -18, 21, 1], ![14, -22, 20, 2], ![42, -21, 14, 7],
          ![8, -12, 26, 1], ![12, -12, 24, 4], ![13, -22, 21, 1], ![24, -24, 18, 3],
          ![10, -15, 25, 1], ![13, -15, 25, 1], ![12, -16, 24, 2], ![17, -24, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -24, 18, 1], ![20, -26, 18, 2], ![13, -23, 21, 1], ![32, -27, 16, 1],
          ![11, -14, 26, 1], ![21, -17, 24, 1], ![48, -24, 0, 24], ![30, -18, 22, 1],
          ![17, -22, 22, 1], ![24, -20, 22, 2], ![11, -15, 26, 1], ![21, -18, 24, 1],
          ![10, -13, 27, 1], ![15, -9, 27, 3], ![14, -8, 28, 2], ![16, -23, 22, 1],
          ![20, -19, 24, 1], ![4, -2, 30, 2], ![13, -3, 30, 1], ![16, -25, 21, 1],
          ![22, -26, 20, 1], ![21, -15, 26, 1], ![24, -28, 18, 2], ![12, -19, 25, 1],
          ![9, 0, 30, 3], ![24, -16, 24, 4], ![17, -19, 25, 1], ![8, -3, 31, 1],
          ![18, -17, 26, 1], ![17, -9, 29, 1], ![20, -20, 24, 2], ![6, -3, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![3, 0, 32, 1], ![24, -8, 28, 2], ![18, -20, 25, 1], ![20, -9, 29, 1],
          ![19, -22, 24, 1], ![11, -19, 26, 1], ![40, -20, 20, 4], ![16, -19, 26, 1],
          ![8, -10, 30, 1], ![10, -8, 30, 2], ![30, -24, 21, 3], ![13, -10, 30, 1],
          ![16, -5, 31, 1], ![7, -11, 30, 1], ![52, -26, 0, 26], ![17, -20, 26, 1],
          ![36, -27, 19, 1], ![36, -12, 24, 6], ![49, -35, 7, 7], ![10, -5, 32, 1],
          ![21, -20, 26, 1], ![17, -14, 29, 1], ![22, -14, 28, 2], ![22, -24, 24, 1],
          ![16, -29, 21, 1], ![48, -24, 16, 8], ![12, -10, 31, 1], ![16, -28, 22, 1],
          ![33, -30, 18, 3], ![25, -18, 27, 1], ![20, -16, 28, 2], ![10, -14, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -14, 30, 1], ![24, -24, 24, 2], ![33, -33, 11, 11], ![54, -27, 0, 27],
          ![22, -22, 26, 1], ![13, -23, 26, 1], ![32, -8, 28, 4], ![18, -23, 26, 1],
          ![8, -10, 32, 1], ![30, -30, 20, 2], ![19, -17, 29, 1], ![20, -25, 25, 1],
          ![18, -15, 30, 1], ![17, -22, 27, 1], ![12, -6, 30, 6], ![20, -15, 30, 1],
          ![20, -30, 22, 1], ![24, -18, 28, 2], ![17, -26, 25, 1], ![8, -12, 32, 1],
          ![2, -1, 35, 1], ![24, -30, 21, 3], ![14, -10, 32, 2], ![16, -25, 26, 1],
          ![20, -23, 27, 1], ![56, -28, 0, 28], ![11, -13, 32, 1], ![13, -18, 30, 1],
          ![22, -25, 26, 1], ![15, -13, 32, 1], ![36, -24, 24, 2], ![18, -18, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -27, 24, 3], ![32, -26, 24, 2], ![25, -19, 29, 1], ![22, -29, 24, 1],
          ![12, -17, 31, 1], ![17, -19, 30, 1], ![60, -40, 0, 4], ![24, -15, 30, 3],
          ![16, -8, 34, 1], ![26, -16, 30, 2], ![17, -27, 26, 1], ![15, -20, 30, 1],
          ![22, -19, 30, 1], ![21, -34, 21, 1], ![16, -14, 32, 2], ![22, -17, 31, 1],
          ![58, -29, 0, 29], ![24, -18, 30, 2], ![18, -24, 27, 3], ![28, -18, 30, 1],
          ![16, -23, 29, 1], ![13, -17, 32, 1], ![16, -20, 30, 2], ![20, -23, 29, 1],
          ![23, -28, 26, 1], ![36, -36, 12, 12], ![20, -30, 25, 1], ![16, -12, 34, 1],
          ![11, -18, 32, 1], ![17, -24, 29, 1], ![24, -38, 18, 2], ![30, -19, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -17, 32, 1], ![20, -10, 34, 2], ![22, -24, 29, 1], ![12, -14, 34, 1],
          ![54, -27, 18, 9], ![21, -28, 27, 1], ![56, -40, 8, 8], ![20, -13, 34, 1],
          ![17, -30, 26, 1], ![36, -16, 30, 2], ![25, -28, 27, 1], ![57, -36, 12, 3],
          ![13, -20, 32, 1], ![17, -22, 31, 1], ![24, -22, 30, 2], ![18, -20, 32, 1],
          ![20, -24, 30, 1], ![16, -14, 34, 2], ![30, -24, 29, 1], ![22, -11, 35, 1],
          ![42, -14, 28, 7], ![11, -19, 33, 1], ![18, -18, 30, 6], ![18, -25, 30, 1],
          ![25, -14, 34, 1], ![24, -16, 32, 4], ![19, -27, 29, 1], ![10, -15, 35, 1],
          ![13, -12, 36, 1], ![36, -42, 15, 3], ![20, -28, 28, 2], ![11, -18, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![62, -31, 0, 31], ![24, -28, 28, 2], ![21, -24, 31, 1], ![38, -27, 27, 1],
          ![22, -26, 30, 1], ![21, -28, 29, 1], ![32, -32, 24, 4], ![12, -19, 34, 1],
          ![24, -24, 30, 3], ![50, -26, 24, 2], ![17, -19, 34, 1], ![16, -14, 36, 1],
          ![22, -25, 31, 1], ![17, -29, 29, 1], ![12, -6, 38, 2], ![48, -21, 27, 3],
          ![22, -29, 29, 1], ![26, -40, 20, 2], ![13, -18, 35, 1], ![10, -13, 37, 1],
          ![18, -28, 30, 1], ![39, -39, 13, 13], ![10, -8, 38, 2], ![28, -35, 25, 1],
          ![23, -28, 30, 1], ![64, -32, 0, 32], ![63, -45, 3, 3], ![14, -7, 35, 7],
          ![36, -27, 29, 1], ![13, -17, 36, 1], ![30, -36, 24, 2], ![20, -29, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -19, 35, 1], ![60, -18, 24, 6], ![13, -20, 35, 1], ![22, -19, 35, 1],
          ![19, -22, 34, 1], ![18, -28, 31, 1], ![20, -12, 36, 4], ![18, -15, 37, 1],
          ![22, -17, 36, 1], ![26, -20, 34, 2], ![15, -23, 34, 1], ![24, -22, 34, 1],
          ![30, -27, 30, 3], ![26, -24, 33, 1], ![16, -26, 32, 2], ![16, -29, 31, 1],
          ![12, -17, 37, 1], ![12, -18, 36, 2], ![33, -13, 36, 1], ![66, -33, 0, 33],
          ![17, -24, 34, 1], ![25, -23, 34, 1], ![26, -26, 32, 2], ![17, -20, 36, 1],
          ![20, -28, 32, 1], ![12, 0, 40, 4], ![17, -30, 31, 1], ![22, -17, 37, 1],
          ![21, -20, 36, 1], ![25, -33, 29, 1], ![18, -12, 36, 6], ![26, -28, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -5, 41, 1], ![14, -8, 40, 2], ![12, -14, 39, 1], ![12, -11, 40, 1],
          ![35, -30, 30, 1], ![63, -45, 9, 9], ![8, -4, 40, 4], ![30, -28, 32, 1],
          ![17, -22, 36, 1], ![12, -16, 38, 2], ![17, -7, 41, 1], ![-1, 8, 44, 1],
          ![18, -30, 32, 1], ![32, -30, 31, 1], ![68, -34, 0, 34], ![23, -30, 32, 1],
          ![15, 6, 42, 3], ![32, -18, 36, 2], ![19, -27, 34, 1], ![16, -29, 33, 1],
          ![8, -7, 42, 1], ![21, -29, 33, 1], ![42, -42, 14, 14], ![18, -27, 33, 3],
          ![36, -28, 32, 1], ![40, -32, 28, 4], ![13, -22, 37, 1], ![16, -28, 34, 1],
          ![18, -33, 31, 1], ![41, -24, 33, 1], ![20, -18, 38, 2], ![28, -25, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -14, 40, 1], ![32, -36, 28, 2], ![21, -33, 30, 3], ![16, -25, 36, 1],
          ![16, -23, 37, 1], ![13, -13, 41, 1], ![48, -16, 32, 8], ![20, -29, 34, 1],
          ![12, -19, 39, 1], ![18, -18, 36, 6], ![21, -37, 29, 1], ![28, -32, 32, 1],
          ![30, -28, 34, 1], ![28, -22, 37, 1], ![6, 0, 44, 2], ![22, -36, 30, 1],
          ![7, -4, 44, 1], ![24, -38, 28, 2], ![11, -15, 41, 1], ![26, -33, 32, 1],
          ![18, -24, 36, 3], ![23, -13, 41, 1], ![14, -10, 42, 2], ![25, -44, 24, 1],
          ![18, -27, 36, 1], ![44, -40, 24, 4], ![31, -25, 36, 1], ![30, -39, 27, 3],
          ![22, -29, 35, 1], ![21, -21, 35, 7], ![20, -30, 34, 2], ![22, -15, 41, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -15, 40, 1], ![40, -26, 34, 2], ![13, -17, 41, 1], ![20, -19, 40, 1],
          ![22, -39, 29, 1], ![20, -30, 35, 1], ![72, -36, 0, 36], ![10, -15, 42, 1],
          ![19, -32, 34, 1], ![26, -34, 32, 2], ![13, -18, 41, 1], ![24, -32, 34, 1],
          ![18, -27, 37, 1], ![36, -30, 33, 3], ![24, -18, 40, 2], ![22, -27, 37, 1],
          ![20, -23, 39, 1], ![22, -28, 36, 2], ![11, -19, 41, 1], ![28, -12, 42, 1],
          ![66, -33, 22, 11], ![40, -38, 29, 1], ![34, -34, 32, 2], ![12, -17, 42, 1],
          ![21, -12, 42, 3], ![16, -8, 40, 8], ![21, -19, 41, 1], ![28, -20, 40, 1],
          ![18, -17, 42, 1], ![17, -20, 41, 1], ![24, -14, 42, 2], ![6, -3, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -34, 34, 1], ![26, -36, 32, 2], ![21, -20, 41, 1], ![74, -37, 0, 37],
          ![26, -19, 41, 1], ![11, -13, 44, 1], ![32, -40, 28, 4], ![18, -33, 35, 1],
          ![21, -18, 42, 1], ![34, -18, 40, 2], ![36, -42, 27, 3], ![15, -24, 40, 1],
          ![17, -24, 40, 1], ![13, -22, 41, 1], ![12, -18, 42, 2], ![18, -32, 36, 1],
          ![25, -18, 42, 1], ![36, -24, 36, 6], ![25, -30, 37, 1], ![28, -23, 40, 1],
          ![18, -20, 42, 1], ![15, -25, 40, 1], ![22, -18, 42, 2], ![6, -9, 46, 1],
          ![70, -21, 28, 7], ![24, -36, 32, 4], ![43, -25, 37, 1], ![18, -33, 36, 1],
          ![30, -30, 36, 3], ![23, -33, 36, 1], ![16, -14, 44, 2], ![25, -20, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -26, 40, 1], ![76, -38, 0, 38], ![21, -28, 39, 1], ![36, -12, 42, 3],
          ![22, -26, 40, 1], ![22, -32, 37, 1], ![32, -20, 40, 4], ![24, -37, 34, 1],
          ![21, -34, 36, 1], ![24, -20, 42, 2], ![19, -17, 44, 1], ![16, -25, 41, 1],
          ![20, -29, 39, 1], ![15, -23, 42, 1], ![60, -30, 30, 6], ![26, -39, 33, 1],
          ![20, -33, 37, 1], ![20, -16, 44, 2], ![21, -23, 42, 1], ![21, -38, 34, 1],
          ![31, -34, 36, 1], ![15, -12, 45, 3], ![26, -26, 40, 2], ![37, -24, 40, 1],
          ![26, -35, 36, 1], ![24, -32, 36, 4], ![23, -15, 45, 1], ![20, -19, 44, 1],
          ![31, -38, 34, 1], ![31, -33, 37, 1], ![34, -40, 32, 2], ![21, -14, 42, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![78, -39, 0, 39], ![36, -50, 24, 2], ![11, -15, 46, 1], ![22, -29, 40, 1],
          ![20, -25, 42, 1], ![23, -27, 41, 1], ![48, -48, 16, 16], ![54, -18, 36, 9],
          ![37, -26, 40, 1], ![42, -36, 34, 2], ![23, -35, 37, 1], ![36, -35, 36, 1],
          ![18, -30, 40, 1], ![15, -19, 45, 1], ![16, -20, 44, 2], ![23, -30, 40, 1],
          ![30, -29, 40, 1], ![20, -20, 44, 2], ![33, -21, 42, 3], ![28, -37, 36, 1],
          ![19, -22, 44, 1], ![13, -20, 45, 1], ![42, -46, 28, 2], ![18, -27, 42, 1],
          ![32, -19, 44, 1], ![72, -36, 24, 12], ![26, -24, 43, 1], ![16, -23, 44, 1],
          ![23, -38, 36, 1], ![35, -35, 37, 1], ![20, -8, 48, 2], ![26, -33, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -38, 36, 1], ![30, -48, 28, 2], ![17, -30, 41, 1], ![20, -28, 42, 1],
          ![30, -24, 42, 3], ![37, -37, 36, 1], ![76, -48, 16, 4], ![23, -18, 46, 1],
          ![20, -24, 44, 1], ![22, -38, 36, 2], ![25, -34, 39, 1], ![36, -36, 36, 3],
          ![26, -42, 34, 1], ![33, -40, 35, 1], ![26, -44, 32, 2], ![17, -20, 46, 1],
          ![18, -33, 40, 1], ![32, -38, 36, 2], ![13, -23, 45, 1], ![27, -24, 44, 1],
          ![18, -23, 45, 1], ![16, -18, 47, 1], ![48, -12, 42, 6], ![22, -40, 36, 1],
          ![28, -33, 40, 1], ![24, -24, 40, 8], ![21, -21, 42, 7], ![10, -13, 49, 1],
          ![23, -30, 42, 1], ![45, -45, 30, 3], ![26, -24, 44, 2], ![10, -10, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![82, -41, 0, 41], ![40, -30, 40, 2], ![22, -24, 45, 1], ![28, -30, 42, 1],
          ![16, -29, 43, 1], ![77, -55, 11, 11], ![48, -56, 20, 4], ![22, -22, 46, 1],
          ![18, -9, 45, 9], ![22, -30, 42, 2], ![13, -23, 46, 1], ![24, -27, 44, 1],
          ![18, -23, 46, 1], ![23, -25, 45, 1], ![44, -54, 24, 2], ![36, -27, 42, 3],
          ![16, -28, 44, 1], ![20, -16, 48, 2], ![17, -26, 45, 1], ![23, -32, 42, 1],
          ![23, -42, 36, 1], ![51, -51, 17, 17], ![26, -44, 34, 2], ![22, -36, 40, 1],
          ![27, -32, 42, 1], ![32, -32, 40, 4], ![21, -15, 48, 3], ![27, -36, 40, 1],
          ![28, -23, 46, 1], ![25, -38, 39, 1], ![32, -26, 44, 2], ![16, -25, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -43, 35, 1], ![84, -42, 0, 42], ![25, -29, 44, 1], ![16, -23, 47, 1],
          ![26, -35, 41, 1], ![27, -35, 41, 1], ![64, -28, 36, 4], ![38, -42, 36, 1],
          ![36, -27, 44, 1], ![6, -6, 52, 2], ![32, -26, 45, 1], ![30, -29, 44, 1],
          ![54, -36, 36, 3], ![21, -18, 49, 1], ![40, -38, 38, 2], ![37, -36, 40, 1],
          ![30, -39, 39, 1], ![16, -6, 52, 2], ![33, -42, 37, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Witnesses :
    Fin 23 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block022Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049_checked :
    ∀ b : Fin 23,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Block022_checked

/-- The checked finite certificate for representative 049. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative049_checked

/-- Escalation code for representative 050. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (1, 4, 12)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 050. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, -1, 0, 1], ![4, -2, 0, 2], ![3, -1, 2, 1], ![6, -3, 0, 3], ![7, 0, 2, 1],
          ![6, -3, 2, 2], ![8, -4, 0, 4], ![8, -6, 1, 1], ![3, 0, 5, 1], ![6, -2, 4, 2],
          ![11, -5, 2, 1], ![4, 1, 6, 1], ![5, -4, 5, 1], ![8, -9, 1, 1], ![12, -6, 0, 6],
          ![4, -4, 6, 1], ![7, -6, 5, 1], ![14, 0, 4, 2], ![8, -1, 7, 1], ![14, -7, 0, 7],
          ![7, -4, 7, 1], ![9, -3, 6, 3], ![12, -6, 4, 4], ![6, -6, 7, 1], ![6, -8, 6, 1],
          ![16, -8, 0, 8], ![7, -5, 8, 1], ![8, -9, 6, 1], ![7, -6, 8, 1],
          ![11, -5, 8, 1], ![16, -12, 2, 2], ![7, -9, 7, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 050. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -9, 0, 9], ![6, 0, 10, 2], ![12, -9, 7, 1], ![11, -8, 8, 1], ![11, -10, 7, 1],
          ![8, -13, 5, 1], ![12, -4, 8, 4], ![21, 0, 6, 3], ![15, -8, 8, 1],
          ![22, -10, 4, 2], ![11, -13, 6, 1], ![8, -1, 12, 1], ![6, -6, 11, 1],
          ![15, -13, 6, 1], ![8, 2, 12, 2], ![10, -12, 8, 1], ![22, -11, 0, 11],
          ![10, -8, 10, 2], ![18, -9, 6, 6], ![8, -6, 12, 1], ![11, -8, 11, 1],
          ![8, -9, 11, 1], ![16, -18, 2, 2], ![7, -5, 13, 1], ![12, -11, 10, 1],
          ![24, -12, 0, 12], ![14, -9, 11, 1], ![8, -3, 14, 1], ![5, -7, 13, 1],
          ![2, -1, 15, 1], ![8, -8, 12, 2], ![6, -8, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 050. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -15, 8, 1], ![14, -12, 10, 2], ![15, -9, 12, 1], ![26, -13, 0, 13],
          ![24, -18, 3, 3], ![10, -13, 11, 1], ![28, 0, 8, 4], ![8, -8, 14, 1],
          ![11, -10, 13, 1], ![16, -2, 14, 2], ![16, -13, 11, 1], ![9, 0, 15, 3],
          ![14, -14, 11, 1], ![23, -21, 2, 1], ![28, -14, 0, 14], ![8, -8, 15, 1],
          ![20, -8, 13, 1], ![14, -8, 14, 2], ![1, 7, 18, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 050. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Witnesses :
    Fin 3 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block002Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050_checked :
    ∀ b : Fin 3,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Block002_checked

/-- The checked finite certificate for representative 050. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative050_checked

/-- Escalation code for representative 051. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 0, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 051. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 1, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 051. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Block000_checked

/-- The checked finite certificate for representative 051. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative051_checked

/-- Escalation code for representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 0, 8)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 0, 1], ![4, 0, 0, 2], ![2, 1, 3, 1], ![6, 0, 0, 3], ![3, -3, 2, 1],
          ![0, 3, 5, 1], ![8, 0, 0, 4], ![4, -4, 3, 1], ![5, -3, 4, 1], ![4, 2, 6, 2],
          ![3, -3, 5, 1], ![4, -5, 4, 1], ![6, -7, 2, 1], ![9, -6, 3, 1], ![12, 0, 0, 6],
          ![2, 1, 8, 1], ![2, 0, 8, 1], ![6, -6, 4, 2], ![7, -3, 7, 1], ![14, 0, 0, 7],
          ![14, -5, 4, 1], ![6, 3, 9, 3], ![0, 6, 10, 2], ![4, -2, 9, 1], ![8, 0, 9, 1],
          ![16, 0, 0, 8], ![6, -7, 7, 1], ![4, -6, 8, 1], ![4, -2, 10, 1], ![4, -5, 9, 1],
          ![8, -8, 6, 2], ![7, -3, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, 0, 0, 9], ![10, -6, 8, 2], ![3, 2, 12, 1], ![7, -5, 10, 1], ![6, 3, 12, 1],
          ![3, -4, 11, 1], ![8, 4, 12, 4], ![9, -9, 6, 3], ![5, -7, 10, 1],
          ![6, -6, 10, 2], ![8, -9, 9, 1], ![4, -4, 12, 1], ![8, -8, 10, 1],
          ![11, -12, 7, 1], ![8, -10, 8, 2], ![12, -8, 10, 1], ![22, 0, 0, 11],
          ![12, -14, 4, 2], ![0, 9, 15, 3], ![8, 1, 14, 1], ![6, -7, 12, 1],
          ![8, -9, 11, 1], ![18, -12, 6, 2], ![4, -6, 13, 1], ![8, -8, 12, 1],
          ![24, 0, 0, 12], ![12, -5, 13, 1], ![4, -5, 14, 1], ![9, -9, 12, 1],
          ![3, -3, 15, 1], ![4, 2, 16, 2], ![8, -14, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -8, 13, 1], ![4, 0, 16, 2], ![7, -9, 13, 1], ![26, 0, 0, 13], ![12, -12, 9, 3],
          ![5, -8, 14, 1], ![12, -12, 8, 4], ![10, -10, 13, 1], ![8, -12, 12, 1],
          ![14, -6, 14, 2], ![-1, 4, 18, 1], ![15, -9, 12, 3], ![6, -2, 17, 1],
          ![7, -8, 15, 1], ![28, 0, 0, 14], ![13, -13, 12, 1], ![4, -4, 17, 1],
          ![28, -10, 8, 2], ![9, -14, 12, 1], ![12, -14, 12, 1], ![17, -13, 12, 1],
          ![7, -10, 15, 1], ![12, 6, 18, 6], ![10, -12, 14, 1], ![12, -10, 15, 1],
          ![0, 12, 20, 4], ![6, -7, 17, 1], ![0, 5, 20, 1], ![5, -5, 18, 1],
          ![9, -9, 15, 3], ![8, -4, 18, 2], ![4, -6, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -13, 14, 1], ![16, 0, 18, 2], ![7, -9, 17, 1], ![11, -17, 12, 1],
          ![8, -4, 19, 1], ![4, -5, 19, 1], ![32, 0, 0, 16], ![14, -6, 18, 1],
          ![12, -15, 12, 3], ![12, -14, 14, 2], ![13, -18, 12, 1], ![7, -9, 18, 1],
          ![9, -9, 18, 1], ![17, -18, 12, 1], ![8, -12, 16, 2], ![18, -21, 6, 3],
          ![8, -12, 17, 1], ![8, -4, 20, 2], ![15, -15, 15, 1], ![34, 0, 0, 17],
          ![14, -17, 14, 1], ![14, 7, 21, 7], ![8, -10, 18, 2], ![7, 1, 22, 1],
          ![9, -7, 20, 1], ![16, -16, 12, 4], ![27, -18, 9, 3], ![8, -8, 20, 1],
          ![12, -14, 17, 1], ![13, -10, 19, 1], ![14, -6, 20, 2], ![10, -13, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![13, -19, 14, 1], ![36, 0, 0, 18], ![13, -18, 15, 1], ![15, -13, 18, 1],
          ![10, -12, 19, 1], ![17, -18, 15, 1], ![20, -12, 16, 4], ![14, -14, 18, 1],
          ![18, -8, 20, 1], ![6, 4, 24, 2], ![8, -9, 21, 1], ![12, -15, 18, 1],
          ![6, 3, 24, 3], ![11, -17, 17, 1], ![14, -10, 20, 2], ![11, -7, 22, 1],
          ![38, 0, 0, 19], ![12, 6, 24, 2], ![5, -2, 24, 1], ![6, 0, 24, 3],
          ![12, -18, 17, 1], ![9, -6, 23, 1], ![6, -8, 22, 2], ![25, -13, 18, 1],
          ![12, -9, 22, 1], ![16, 8, 24, 8], ![15, -5, 23, 1], ![4, -5, 24, 1],
          ![18, -13, 20, 1], ![19, -15, 19, 1], ![18, -18, 12, 6], ![10, -15, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -15, 20, 1], ![10, -14, 20, 2], ![7, -3, 25, 1], ![5, -7, 24, 1],
          ![8, -14, 21, 1], ![21, -9, 21, 3], ![12, -12, 20, 4], ![18, -24, 14, 1],
          ![10, -18, 19, 1], ![16, -18, 18, 2], ![15, -18, 19, 1], ![12, -13, 22, 1],
          ![10, -17, 20, 1], ![15, -20, 18, 1], ![8, -8, 24, 2], ![22, -19, 18, 1],
          ![42, 0, 0, 21], ![16, -16, 20, 2], ![9, -10, 24, 1], ![12, -18, 20, 1],
          ![14, -21, 18, 1], ![13, -10, 24, 1], ![22, -24, 14, 2], ![42, -15, 12, 3],
          ![12, -8, 25, 1], ![16, -20, 16, 4], ![15, -13, 23, 1], ![22, -28, 12, 1],
          ![2, 1, 28, 1], ![11, -2, 27, 1], ![24, -16, 20, 2], ![10, -10, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -12, 24, 1], ![44, 0, 0, 22], ![18, 9, 27, 9], ![11, -17, 22, 1],
          ![13, -17, 22, 1], ![15, -15, 23, 1], ![24, -28, 8, 4], ![14, -4, 27, 1],
          ![8, -14, 24, 1], ![0, 18, 30, 6], ![13, -14, 24, 1], ![4, -4, 28, 1],
          ![14, -24, 18, 1], ![11, -7, 27, 1], ![16, 2, 28, 2], ![8, -8, 27, 1],
          ![13, -15, 24, 1], ![12, -14, 24, 2], ![15, -22, 20, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Witnesses :
    Fin 7 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block006Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052_checked :
    ∀ b : Fin 7,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Block006_checked

/-- The checked finite certificate for representative 052. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative052_checked

/-- Escalation code for representative 053. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 0, 9)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 053. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 1, 1, 1], ![2, 2, 2, 2], ![5, -2, 0, 1], ![3, 3, 3, 3], ![2, 1, 4, 1],
          ![6, -4, 1, 1], ![4, 4, 4, 4], ![7, -5, 1, 1], ![4, -3, 4, 1], ![10, -4, 0, 2],
          ![1, 6, 6, 1], ![0, 3, 7, 1], ![1, 1, 7, 1], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 053. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Block000_checked

/-- The checked finite certificate for representative 053. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative053_checked

/-- Escalation code for representative 054. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 0, 10)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 054. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 2, 1, 1], ![0, 4, 2, 2], ![3, -2, 1, 1], ![0, 6, 3, 3], ![1, 3, 4, 1],
          ![6, -1, 3, 1], ![0, 8, 4, 4], ![2, 0, 5, 1], ![6, -2, 4, 1], ![6, -4, 2, 2],
          ![1, 0, 6, 1], ![3, -1, 6, 1], ![5, -5, 4, 1], ![8, -3, 5, 1], ![0, 12, 6, 6],
          ![8, -2, 6, 1], ![2, 2, 8, 1], ![2, 6, 8, 2], ![5, -3, 7, 1], ![0, 14, 7, 7],
          ![6, -1, 8, 1], ![9, -6, 3, 3], ![12, -2, 6, 2], ![6, -7, 6, 1], ![8, -7, 6, 1],
          ![0, 16, 8, 8], ![5, -8, 6, 1], ![8, -2, 9, 1], ![10, -8, 6, 1], ![7, -6, 8, 1],
          ![4, 0, 10, 2], ![3, -3, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 054. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![0, 18, 9, 9], ![12, -4, 8, 2], ![7, -6, 9, 1], ![8, -8, 8, 1], ![5, -5, 10, 1],
          ![5, -3, 11, 1], ![12, -8, 4, 4], ![3, 9, 12, 3], ![13, -11, 6, 1],
          ![2, 0, 12, 2], ![6, -5, 11, 1], ![5, -3, 12, 1], ![10, -7, 10, 1],
          ![7, -8, 10, 1], ![6, -2, 12, 2], ![10, -6, 11, 1], ![0, 22, 11, 11],
          ![10, -10, 8, 2], ![18, -3, 9, 3], ![20, -11, 6, 1], ![2, -1, 14, 1],
          ![12, -11, 9, 1], ![16, -6, 10, 2], ![8, -12, 9, 1], ![12, -13, 8, 1],
          ![0, 24, 12, 12], ![7, -6, 13, 1], ![10, -8, 12, 1], ![10, -16, 6, 1],
          ![9, -12, 10, 1], ![16, -4, 12, 2], ![18, -13, 8, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 054. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, 0, 15, 1], ![4, 4, 16, 2], ![8, -3, 15, 1], ![0, 26, 13, 13], ![6, 0, 15, 3],
          ![5, -5, 15, 1], ![4, 12, 16, 4], ![11, -7, 14, 1], ![6, -10, 13, 1],
          ![10, -6, 14, 2], ![11, -10, 13, 1], ![18, -6, 12, 3], ![10, -15, 10, 1],
          ![9, -7, 15, 1], ![0, 28, 14, 14], ![10, -13, 12, 1], ![8, -8, 15, 1],
          ![12, -2, 16, 2], ![1, 0, 18, 1], ![10, -6, 16, 1], ![7, -11, 14, 1],
          ![17, -11, 13, 1], ![18, -12, 6, 6], ![11, -7, 16, 1], ![10, -16, 11, 1],
          ![24, -4, 12, 4], ![11, -12, 14, 1], ![8, -14, 13, 1], ![18, -19, 8, 1],
          ![3, 0, 18, 3], ![12, -14, 12, 2], ![6, -5, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 054. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![6, -10, 16, 1], ![16, -14, 12, 2], ![11, -10, 16, 1], ![11, -5, 18, 1],
          ![10, -18, 11, 1], ![16, -15, 13, 1], ![0, 32, 16, 16], ![12, -16, 13, 1],
          ![9, -3, 18, 3], ![10, -16, 12, 2], ![7, -8, 18, 1], ![10, -18, 12, 1],
          ![6, -6, 19, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 054. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Witnesses :
    Fin 4 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block003Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054_checked :
    ∀ b : Fin 4,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Block003_checked

/-- The checked finite certificate for representative 054. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative054_checked

end Freely290
