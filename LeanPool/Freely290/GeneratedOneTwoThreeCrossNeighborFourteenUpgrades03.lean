/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationCore

/-! # Generated one two three cross neighbor fourteen upgrades 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 3, 6)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 1, 1, 1], ![2, 2, 2, 2], ![3, -2, 2, 1], ![3, 3, 3, 3], ![6, -1, 3, 1],
          ![7, -2, 3, 1], ![4, 4, 4, 4], ![2, -2, 5, 1], ![6, -6, 2, 1], ![6, -4, 4, 2],
          ![3, -4, 5, 1], ![2, 0, 7, 1], ![2, -1, 7, 1], ![3, -2, 7, 1], ![6, 6, 6, 6],
          ![8, -6, 5, 1], ![8, -2, 7, 1], ![12, -2, 6, 2], ![7, -1, 8, 1], ![7, 7, 7, 7],
          ![6, 6, 8, 1], ![9, -6, 6, 3], ![14, -4, 6, 2], ![6, -7, 7, 1], ![8, -7, 7, 1],
          ![8, 8, 8, 8], ![7, 0, 10, 1], ![1, 1, 11, 1], ![12, -10, 5, 1],
          ![3, -4, 10, 1], ![4, -4, 10, 2], ![8, -4, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 9, 9, 9], ![12, -12, 4, 2], ![5, -6, 10, 1], ![6, -4, 11, 1], ![7, -11, 7, 1],
          ![7, -7, 10, 1], ![12, -8, 8, 4], ![18, -3, 9, 3], ![8, -12, 7, 1],
          ![6, -8, 10, 2], ![11, -11, 8, 1], ![8, -7, 11, 1], ![13, -5, 11, 1],
          ![3, 1, 14, 1], ![4, 0, 14, 2], ![6, -4, 13, 1], ![11, 11, 11, 11],
          ![4, -2, 14, 2], ![21, -6, 9, 3], ![11, -9, 11, 1], ![6, -6, 13, 1],
          ![3, -4, 14, 1], ![6, -4, 14, 2], ![7, -7, 13, 1], ![2, -2, 15, 1],
          ![12, 12, 12, 12], ![5, -8, 13, 1], ![12, -7, 13, 1], ![10, -10, 12, 1],
          ![13, -4, 14, 1], ![16, -12, 10, 2], ![5, -5, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -5, 15, 1], ![16, -4, 14, 2], ![5, -6, 15, 1], ![13, 13, 13, 13],
          ![6, -6, 15, 3], ![8, -9, 14, 1], ![24, -4, 12, 4], ![11, -11, 13, 1],
          ![12, -11, 13, 1], ![14, -2, 16, 2], ![7, -12, 13, 1], ![18, -18, 6, 3],
          ![12, -12, 13, 1], ![6, -7, 16, 1], ![14, 14, 14, 14], ![5, -5, 17, 1],
          ![7, -5, 17, 1], ![12, 12, 16, 2], ![10, -15, 12, 1], ![12, -10, 15, 1],
          ![10, -14, 13, 1], ![5, -4, 18, 1], ![18, -12, 12, 6], ![12, -6, 17, 1],
          ![13, -11, 15, 1], ![28, -8, 12, 4], ![11, -4, 18, 1], ![8, -14, 14, 1],
          ![18, -17, 11, 1], ![9, -12, 15, 3], ![12, -14, 14, 2], ![12, -16, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -4, 19, 1], ![16, -14, 14, 2], ![5, -8, 18, 1], ![8, -14, 15, 1],
          ![10, -8, 18, 1], ![13, -14, 15, 1], ![16, 16, 16, 16], ![11, -11, 17, 1],
          ![6, 0, 21, 3], ![14, 0, 20, 2], ![15, -8, 18, 1], ![18, -14, 15, 1],
          ![10, -14, 16, 1], ![13, -12, 17, 1], ![2, 2, 22, 2], ![6, -3, 21, 3],
          ![8, -9, 19, 1], ![24, -20, 10, 2], ![7, -7, 20, 1], ![17, 17, 17, 17],
          ![13, -9, 19, 1], ![21, -14, 14, 7], ![6, -8, 20, 2], ![9, -5, 21, 1],
          ![6, -2, 22, 1], ![8, -8, 20, 4], ![9, -6, 21, 3], ![12, -15, 17, 1],
          ![6, -7, 21, 1], ![11, -17, 16, 1], ![16, -8, 20, 2], ![10, -10, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -15, 17, 1], ![18, 18, 18, 18], ![15, -14, 18, 1], ![6, -6, 22, 1],
          ![6, -9, 21, 1], ![17, -16, 17, 1], ![24, -24, 8, 4], ![13, -17, 17, 1],
          ![8, -14, 19, 1], ![10, -12, 20, 2], ![11, -16, 18, 1], ![15, -9, 21, 1],
          ![24, -18, 15, 3], ![18, -11, 20, 1], ![12, -8, 22, 2], ![13, -21, 15, 1],
          ![19, 19, 19, 19], ![14, -22, 14, 2], ![11, -6, 23, 1], ![24, -6, 21, 3],
          ![18, -10, 21, 1], ![13, -12, 21, 1], ![14, -14, 20, 2], ![22, -16, 18, 1],
          ![10, -8, 23, 1], ![24, -16, 16, 8], ![11, -11, 22, 1], ![12, 3, 25, 1],
          ![10, -9, 23, 1], ![11, -19, 18, 1], ![36, -6, 18, 6], ![18, -24, 14, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -21, 13, 1], ![16, -24, 14, 2], ![21, -12, 21, 1], ![9, -15, 21, 1],
          ![7, -11, 23, 1], ![21, -3, 24, 3], ![12, -16, 20, 4], ![8, -6, 25, 1],
          ![13, -19, 19, 1], ![22, -22, 16, 2], ![25, -20, 17, 1], ![12, -12, 23, 1],
          ![18, -19, 19, 1], ![16, -21, 18, 1], ![16, -14, 22, 2], ![10, -13, 23, 1],
          ![21, 21, 21, 21], ![26, -10, 22, 2], ![15, -15, 22, 1], ![8, -9, 25, 1],
          ![23, -19, 19, 1], ![11, -16, 22, 1], ![6, 2, 28, 2], ![18, 18, 24, 3],
          ![18, -26, 15, 1], ![8, 0, 28, 4], ![17, -16, 22, 1], ![20, -13, 23, 1],
          ![5, -5, 27, 1], ![22, -15, 22, 1], ![12, -8, 26, 2], ![15, -19, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -19, 21, 1], ![22, 22, 22, 22], ![27, -18, 18, 9], ![22, -20, 20, 1],
          ![12, -12, 25, 1], ![13, -20, 21, 1], ![8, -4, 28, 4], ![11, -7, 27, 1],
          ![12, -17, 23, 1], ![42, -12, 18, 6], ![19, -20, 21, 1], ![20, -11, 25, 1],
          ![17, -17, 23, 1], ![17, -6, 27, 1], ![22, -18, 22, 2], ![8, -12, 26, 1],
          ![18, -24, 19, 1], ![12, -12, 26, 2], ![7, -10, 27, 1], ![23, 23, 23, 23],
          ![18, -21, 21, 3], ![17, -26, 18, 1], ![6, -8, 28, 2], ![42, -7, 21, 7],
          ![16, -19, 23, 1], ![12, -8, 28, 4], ![16, -21, 22, 1], ![24, -21, 21, 3],
          ![28, -20, 21, 1], ![15, -16, 25, 1], ![14, -14, 26, 2], ![23, -7, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -14, 26, 1], ![4, -4, 30, 2], ![15, -25, 20, 1], ![18, -22, 22, 1],
          ![20, -16, 25, 1], ![7, -11, 28, 1], ![24, 24, 24, 24], ![17, -21, 23, 1],
          ![21, -11, 27, 1], ![10, -16, 26, 2], ![19, -15, 26, 1], ![8, -6, 30, 1],
          ![21, -21, 23, 1], ![21, 0, 30, 3], ![24, -14, 26, 2], ![10, -15, 27, 1],
          ![13, -19, 25, 1], ![20, -20, 24, 2], ![16, -17, 26, 1], ![2, 0, 32, 1],
          ![18, -19, 25, 1], ![15, -13, 28, 1], ![26, -8, 28, 2], ![12, -20, 25, 1],
          ![3, 3, 33, 3], ![32, -24, 20, 4], ![17, -20, 25, 1], ![21, -31, 17, 1],
          ![16, -14, 28, 1], ![11, -19, 26, 1], ![10, -10, 30, 2], ![36, -30, 15, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -21, 25, 1], ![14, -10, 30, 2], ![23, -4, 30, 1], ![16, -26, 22, 1],
          ![18, -32, 17, 1], ![13, -20, 26, 1], ![32, -8, 28, 4], ![12, -22, 25, 1],
          ![16, -16, 28, 1], ![10, -12, 30, 2], ![9, -12, 30, 3], ![23, -17, 27, 1],
          ![18, -7, 31, 1], ![9, -10, 31, 1], ![26, 26, 26, 26], ![22, -22, 25, 1],
          ![16, -26, 23, 1], ![12, -12, 30, 6], ![49, -14, 21, 7], ![12, -20, 27, 1],
          ![22, -30, 20, 1], ![13, -22, 26, 1], ![16, -18, 28, 2], ![3, 9, 35, 1],
          ![8, -12, 31, 1], ![48, -8, 24, 8], ![11, -19, 28, 1], ![12, -21, 27, 1],
          ![24, -12, 30, 3], ![27, -26, 23, 1], ![22, -22, 26, 2], ![12, -10, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -16, 27, 1], ![24, -22, 26, 2], ![33, -22, 22, 11], ![27, 27, 27, 27],
          ![22, -21, 27, 1], ![11, -14, 31, 1], ![28, -4, 32, 4], ![16, -24, 26, 1],
          ![8, -12, 32, 1], ![14, -24, 26, 2], ![12, -21, 28, 1], ![9, -15, 31, 1],
          ![18, -26, 25, 1], ![23, -22, 27, 1], ![36, -36, 12, 6], ![21, -29, 23, 1],
          ![20, -14, 31, 1], ![24, -24, 26, 2], ![19, -25, 26, 1], ![26, -22, 27, 1],
          ![11, -11, 33, 1], ![15, -18, 30, 3], ![12, -14, 32, 2], ![30, -25, 25, 1],
          ![28, -22, 27, 1], ![28, 28, 28, 28], ![5, -6, 35, 1], ![17, -11, 33, 1],
          ![23, -15, 31, 1], ![18, -19, 30, 1], ![10, -10, 34, 2], ![10, -13, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -12, 33, 3], ![14, -10, 34, 2], ![15, -20, 30, 1], ![12, -16, 32, 1],
          ![22, -25, 27, 1], ![23, -19, 30, 1], ![24, 24, 32, 4], ![21, -33, 21, 3],
          ![16, -26, 27, 1], ![20, -30, 24, 2], ![11, -17, 32, 1], ![16, -19, 31, 1],
          ![10, 0, 37, 1], ![16, -17, 32, 1], ![24, -20, 30, 2], ![26, -17, 31, 1],
          ![29, 29, 29, 29], ![20, -28, 26, 2], ![21, -21, 30, 3], ![26, -26, 27, 1],
          ![12, -16, 33, 1], ![15, -10, 35, 1], ![10, -8, 36, 2], ![16, -26, 28, 1],
          ![13, -11, 35, 1], ![36, -24, 24, 12], ![19, -5, 36, 1], ![12, -17, 33, 1],
          ![22, -26, 28, 1], ![11, -9, 36, 1], ![24, -12, 34, 2], ![17, -17, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -27, 27, 1], ![26, -22, 30, 2], ![13, -22, 31, 1], ![16, -22, 31, 1],
          ![54, -9, 27, 9], ![22, -27, 28, 1], ![56, -16, 24, 8], ![22, -17, 33, 1],
          ![8, -14, 35, 1], ![22, -8, 36, 2], ![12, -21, 32, 1], ![24, -36, 21, 3],
          ![15, -19, 33, 1], ![15, -25, 30, 1], ![16, -28, 28, 2], ![10, -15, 35, 1],
          ![12, -15, 35, 1], ![36, -34, 22, 2], ![27, -36, 22, 1], ![21, -19, 33, 1],
          ![14, -14, 35, 7], ![16, -29, 28, 1], ![18, -24, 30, 6], ![18, -32, 26, 1],
          ![18, -26, 30, 1], ![24, -28, 28, 4], ![5, -8, 38, 1], ![12, -21, 33, 1],
          ![10, -8, 38, 1], ![33, -33, 24, 3], ![24, -32, 26, 2], ![18, -25, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 31, 31, 31], ![16, -8, 38, 2], ![13, -12, 37, 1], ![32, -17, 33, 1],
          ![12, -22, 33, 1], ![22, -27, 30, 1], ![32, -28, 28, 4], ![28, -22, 32, 1],
          ![24, -21, 33, 3], ![10, -16, 36, 2], ![19, -15, 36, 1], ![30, -26, 30, 1],
          ![22, -22, 33, 1], ![11, -11, 38, 1], ![16, -28, 30, 2], ![39, -15, 33, 3],
          ![28, -32, 27, 1], ![20, -16, 36, 2], ![20, -25, 32, 1], ![8, -9, 39, 1],
          ![10, -15, 37, 1], ![39, -26, 26, 13], ![26, -28, 30, 2], ![16, -24, 33, 1],
          ![22, -32, 28, 1], ![32, 32, 32, 32], ![9, 3, 42, 3], ![42, -42, 14, 7],
          ![12, -16, 37, 1], ![15, -13, 38, 1], ![22, -22, 34, 2], ![13, -21, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -21, 35, 1], ![12, 0, 42, 6], ![15, -19, 36, 1], ![11, -17, 37, 1],
          ![13, -17, 37, 1], ![20, -13, 38, 1], ![28, 0, 40, 4], ![31, -27, 31, 1],
          ![12, -22, 35, 1], ![30, -16, 36, 2], ![17, -22, 35, 1], ![20, -14, 38, 1],
          ![18, -12, 39, 3], ![26, -27, 32, 1], ![36, -28, 30, 2], ![12, -16, 38, 1],
          ![22, -22, 35, 1], ![20, -28, 32, 2], ![19, -30, 31, 1], ![33, 33, 33, 33],
          ![30, -35, 27, 1], ![13, -14, 39, 1], ![26, -24, 34, 2], ![30, -29, 31, 1],
          ![32, -35, 27, 1], ![4, 4, 44, 4], ![21, -16, 38, 1], ![12, -12, 40, 1],
          ![12, -20, 37, 1], ![15, -20, 37, 1], ![12, -6, 42, 6], ![36, -26, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -20, 36, 1], ![16, -18, 38, 2], ![31, -19, 36, 1], ![23, -37, 27, 1],
          ![20, -30, 32, 1], ![63, -18, 27, 9], ![48, -40, 20, 4], ![17, -21, 37, 1],
          ![20, -25, 35, 1], ![14, -14, 40, 2], ![31, -14, 38, 1], ![20, -29, 33, 1],
          ![21, -29, 33, 1], ![27, -40, 25, 1], ![34, 34, 34, 34], ![16, -22, 37, 1],
          ![33, -27, 33, 3], ![26, -18, 38, 2], ![15, -15, 40, 1], ![27, -25, 35, 1],
          ![16, -12, 41, 1], ![23, -26, 35, 1], ![42, -28, 28, 14], ![18, -18, 39, 3],
          ![27, -21, 37, 1], ![12, -16, 40, 4], ![16, -21, 38, 1], ![13, -19, 39, 1],
          ![10, -14, 41, 1], ![11, -11, 42, 1], ![18, -10, 42, 2], ![18, -19, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -31, 33, 1], ![12, -4, 44, 2], ![9, -12, 42, 3], ![9, -15, 41, 1],
          ![6, -9, 43, 1], ![13, -12, 42, 1], ![16, -16, 40, 8], ![26, -31, 33, 1],
          ![35, -29, 33, 1], ![18, -12, 42, 6], ![25, -36, 30, 1], ![15, -25, 37, 1],
          ![17, -25, 37, 1], ![18, -27, 36, 1], ![24, -30, 34, 2], ![18, -29, 35, 1],
          ![30, -40, 27, 1], ![12, -14, 42, 2], ![23, -27, 36, 1], ![11, -17, 41, 1],
          ![21, -21, 39, 3], ![15, -24, 38, 1], ![22, -34, 32, 2], ![22, -41, 27, 1],
          ![12, -20, 40, 1], ![32, -16, 40, 4], ![17, -30, 35, 1], ![6, -6, 45, 3],
          ![25, -33, 33, 1], ![21, -28, 35, 7], ![20, -20, 40, 2], ![10, -13, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -27, 37, 1], ![34, -30, 34, 2], ![16, -29, 36, 1], ![21, -27, 37, 1],
          ![11, -19, 41, 1], ![17, -16, 42, 1], ![36, 36, 36, 36], ![33, -29, 35, 1],
          ![12, -7, 45, 1], ![30, -28, 36, 2], ![17, -26, 38, 1], ![18, -24, 39, 1],
          ![30, -24, 38, 1], ![15, -24, 39, 3], ![12, -12, 44, 2], ![30, -34, 33, 1],
          ![28, -31, 35, 1], ![12, -18, 42, 2], ![19, -20, 41, 1], ![22, -32, 35, 1],
          ![66, -11, 33, 11], ![31, -29, 36, 1], ![34, -32, 34, 2], ![26, -19, 41, 1],
          ![36, -21, 39, 3], ![48, -48, 16, 8], ![27, -16, 42, 1], ![28, -24, 39, 1],
          ![8, -14, 44, 1], ![21, -36, 33, 1], ![26, -34, 34, 2], ![30, -30, 36, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -24, 40, 1], ![16, -28, 38, 2], ![27, -36, 33, 1], ![37, 37, 37, 37],
          ![22, -30, 37, 1], ![17, -20, 42, 1], ![20, -24, 40, 4], ![34, -30, 36, 1],
          ![40, -30, 35, 1], ![22, -32, 36, 2], ![39, -12, 42, 3], ![26, -32, 36, 1],
          ![22, -20, 42, 1], ![16, -21, 42, 1], ![30, -18, 42, 2], ![11, -19, 43, 1],
          ![28, -24, 40, 1], ![48, -36, 30, 6], ![25, -20, 42, 1], ![36, -39, 31, 1],
          ![16, -24, 41, 1], ![13, -22, 42, 1], ![36, -22, 40, 2], ![20, -24, 41, 1],
          ![14, 0, 49, 7], ![24, -16, 44, 4], ![21, -32, 37, 1], ![12, -15, 45, 1],
          ![15, -15, 45, 3], ![31, -29, 38, 1], ![26, -42, 30, 2], ![18, -29, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -25, 41, 1], ![38, 38, 38, 38], ![22, -27, 40, 1], ![21, -15, 45, 3],
          ![17, -21, 43, 1], ![15, -16, 45, 1], ![28, -44, 28, 4], ![30, -26, 40, 1],
          ![38, -32, 36, 1], ![22, -12, 46, 2], ![19, -35, 36, 1], ![12, -22, 43, 1],
          ![20, -16, 45, 1], ![17, -32, 38, 1], ![48, -12, 42, 6], ![22, -32, 38, 1],
          ![25, -15, 45, 1], ![36, -20, 42, 2], ![23, -19, 44, 1], ![16, -27, 41, 1],
          ![18, -27, 41, 1], ![15, -18, 45, 3], ![26, -24, 42, 2], ![22, -17, 45, 1],
          ![16, -12, 47, 1], ![28, -28, 40, 4], ![20, -33, 38, 1], ![18, -12, 47, 1],
          ![33, -25, 41, 1], ![27, -22, 43, 1], ![44, -32, 36, 2], ![14, -7, 49, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 39, 39, 39], ![20, -16, 46, 2], ![21, -26, 42, 1], ![20, -24, 43, 1],
          ![27, -35, 37, 1], ![23, -37, 36, 1], ![48, -32, 32, 16], ![18, -18, 45, 9],
          ![31, -41, 33, 1], ![22, -22, 44, 2], ![18, -27, 42, 1], ![20, -29, 41, 1],
          ![21, -29, 41, 1], ![37, -32, 38, 1], ![24, 6, 50, 2], ![13, -21, 45, 1],
          ![15, -21, 45, 1], ![20, -18, 46, 2], ![24, -27, 42, 3], ![20, -15, 47, 1],
          ![32, -30, 40, 1], ![17, -26, 43, 1], ![22, -38, 36, 2], ![22, -15, 47, 1],
          ![18, -24, 44, 1], ![72, -12, 36, 12], ![30, -31, 40, 1], ![18, -34, 39, 1],
          ![26, -37, 37, 1], ![13, -20, 46, 1], ![36, -48, 28, 2], ![18, -17, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -27, 43, 1], ![64, -42, 26, 2], ![19, -20, 46, 1], ![28, -34, 39, 1],
          ![33, -33, 39, 3], ![27, -36, 38, 1], ![32, -48, 28, 4], ![33, -37, 37, 1],
          ![28, -24, 44, 1], ![42, -24, 42, 2], ![27, -45, 32, 1], ![36, -33, 39, 3],
          ![27, -27, 43, 1], ![13, -24, 45, 1], ![18, -30, 42, 2], ![18, -24, 45, 1],
          ![50, -36, 35, 1], ![14, -22, 46, 2], ![25, -30, 42, 1], ![18, -22, 46, 1],
          ![26, -32, 41, 1], ![23, -24, 45, 1], ![42, -6, 48, 6], ![28, -32, 41, 1],
          ![15, -25, 45, 1], ![24, -32, 40, 8], ![21, -14, 49, 7], ![20, -25, 45, 1],
          ![12, -12, 50, 1], ![21, -36, 39, 3], ![16, -12, 50, 2], ![26, -29, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 41, 41, 41], ![26, -38, 38, 2], ![33, -32, 41, 1], ![30, -38, 38, 1],
          ![18, -32, 42, 1], ![77, -22, 33, 11], ![44, -44, 32, 4], ![20, -34, 41, 1],
          ![54, -54, 18, 9], ![50, -40, 34, 2], ![21, -24, 46, 1], ![20, -36, 40, 1],
          ![26, -34, 41, 1], ![35, -38, 38, 1], ![24, -24, 46, 2], ![36, -36, 39, 3],
          ![21, -31, 43, 1], ![36, -38, 38, 2], ![19, -25, 46, 1], ![27, -41, 37, 1],
          ![19, -35, 41, 1], ![51, -34, 34, 17], ![32, -42, 36, 2], ![27, -31, 43, 1],
          ![26, -22, 47, 1], ![32, -28, 44, 4], ![18, -21, 48, 3], ![28, -35, 41, 1],
          ![30, -24, 46, 1], ![27, -37, 40, 1], ![20, -26, 46, 2], ![23, -39, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -21, 47, 1], ![42, 42, 42, 42], ![30, -19, 48, 1], ![28, -39, 39, 1],
          ![20, -16, 50, 1], ![32, -37, 40, 1], ![52, -20, 44, 4], ![34, -35, 41, 1],
          ![15, -25, 47, 1], ![30, -30, 44, 2], ![27, -21, 48, 1], ![20, -25, 47, 1],
          ![15, -15, 51, 3], ![31, -41, 38, 1], ![16, -18, 50, 2], ![21, -37, 41, 1],
          ![23, -37, 41, 1], ![46, -38, 38, 2], ![41, -32, 42, 1], ![21, -15, 51, 3],
          ![22, -30, 45, 1], ![21, -34, 43, 1], ![22, -32, 44, 2], ![38, -39, 39, 1],
          ![22, -26, 47, 1], ![12, 4, 56, 4], ![18, -19, 50, 1], ![2, -2, 55, 1],
          ![26, -36, 42, 1], ![16, -29, 46, 1], ![36, 36, 48, 6], ![18, -27, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -34, 43, 1], ![36, -52, 30, 2], ![17, -20, 50, 1], ![43, 43, 43, 43],
          ![23, -27, 47, 1], ![30, -45, 36, 3], ![16, 0, 56, 8], ![78, -13, 39, 13],
          ![28, -31, 45, 1], ![34, -32, 44, 2], ![17, -32, 45, 1], ![21, -39, 41, 1],
          ![18, -34, 44, 1], ![23, -30, 46, 1], ![40, -26, 46, 2], ![11, -19, 51, 1],
          ![36, -30, 45, 3], ![10, -10, 54, 2], ![27, -32, 45, 1], ![12, -22, 50, 1],
          ![28, -34, 44, 1], ![17, -22, 50, 1], ![44, -30, 44, 2], ![30, -42, 39, 3],
          ![21, -19, 51, 1], ![24, -16, 52, 4], ![23, -40, 41, 1], ![22, -22, 50, 1],
          ![56, -42, 35, 7], ![37, -26, 47, 1], ![30, -38, 42, 2], ![40, -30, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -19, 51, 1], ![32, -38, 42, 2], ![15, -12, 54, 3], ![20, -30, 47, 1],
          ![18, -34, 45, 1], ![23, -32, 46, 1], ![44, 44, 44, 44], ![34, -40, 41, 1],
          ![60, -29, 41, 1], ![54, -36, 36, 18], ![37, -32, 45, 1], ![20, -38, 43, 1],
          ![28, -34, 45, 1], ![13, -22, 51, 1], ![44, -40, 40, 2], ![31, -11, 53, 1],
          ![21, -31, 47, 1], ![24, -24, 50, 2], ![25, -40, 42, 1], ![12, -20, 52, 1],
          ![36, -18, 51, 3], ![35, -21, 50, 1], ![26, -40, 42, 2], ![27, -35, 45, 1],
          ![32, -46, 38, 1], ![16, -8, 56, 8], ![45, -44, 38, 1], ![39, -33, 45, 3],
          ![26, -39, 43, 1], ![21, -34, 46, 1], ![22, -14, 54, 2], ![20, -36, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -26, 50, 1], ![24, -34, 46, 2], ![25, -36, 45, 1], ![56, -14, 49, 7],
          ![11, -19, 53, 1], ![23, -26, 50, 1], ![84, -24, 36, 12], ![35, -35, 45, 1],
          ![30, -34, 46, 1], ![38, -40, 42, 2], ![19, -35, 46, 1], ![20, -19, 53, 1],
          ![38, -42, 41, 1], ![33, -12, 54, 3], ![40, -22, 50, 2], ![18, -25, 51, 1],
          ![19, -25, 51, 1], ![34, -34, 46, 2], ![23, -39, 44, 1], ![30, -26, 50, 1],
          ![42, -40, 42, 1], ![31, -42, 42, 1], ![34, -12, 54, 2], ![22, -41, 43, 1],
          ![24, -42, 42, 3], ![44, -36, 44, 4], ![35, -45, 40, 1], ![17, -15, 55, 1],
          ![28, -22, 52, 1], ![34, -35, 46, 1], ![16, -24, 52, 2], ![54, -51, 33, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -41, 43, 1], ![36, -48, 38, 2], ![20, -33, 48, 1], ![20, -35, 47, 1],
          ![22, -35, 47, 1], ![40, -45, 40, 1], ![24, -24, 52, 4], ![12, -10, 57, 1],
          ![21, -27, 51, 1], ![14, -20, 54, 2], ![27, -36, 45, 9], ![27, -21, 53, 1],
          ![17, -17, 55, 1], ![43, -36, 45, 1], ![46, 46, 46, 46], ![20, -34, 48, 1],
          ![20, -30, 50, 1], ![36, -42, 42, 6], ![43, -42, 42, 1], ![28, -27, 51, 1],
          ![16, -26, 52, 1], ![25, -30, 50, 1], ![34, -52, 36, 2], ![38, -45, 41, 1],
          ![36, -51, 37, 1], ![12, -16, 56, 4], ![25, -40, 45, 1], ![13, -19, 55, 1],
          ![36, -48, 39, 3], ![21, -24, 53, 1], ![84, -14, 42, 14], ![21, -37, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -37, 47, 1], ![32, -38, 46, 2], ![57, -38, 38, 19], ![24, -12, 57, 3],
          ![25, -29, 51, 1], ![26, -39, 46, 1], ![24, -16, 56, 8], ![26, -47, 41, 1],
          ![23, -41, 45, 1], ![32, -42, 44, 2], ![19, -30, 51, 1], ![22, -36, 48, 1],
          ![37, -21, 53, 1], ![23, -30, 51, 1], ![48, -42, 42, 6], ![16, -26, 53, 1],
          ![15, -21, 55, 1], ![56, -40, 42, 2], ![23, -40, 46, 1], ![47, 47, 47, 47],
          ![22, -26, 53, 1], ![15, -24, 54, 3], ![30, -32, 50, 2], ![22, -42, 45, 1],
          ![32, -36, 48, 1], ![28, -28, 52, 4], ![42, -51, 38, 1], ![17, -27, 53, 1],
          ![42, -40, 45, 1], ![27, -37, 48, 1], ![46, -14, 54, 2], ![22, -27, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -42, 45, 3], ![32, -28, 52, 2], ![31, -47, 42, 1], ![18, -34, 50, 1],
          ![41, -37, 47, 1], ![49, -7, 56, 7], ![8, -8, 60, 4], ![30, -24, 54, 3],
          ![42, -46, 42, 1], ![30, -50, 40, 2], ![31, -46, 43, 1], ![22, -40, 47, 1],
          ![46, -47, 41, 1], ![38, -47, 42, 1], ![36, -44, 44, 2], ![30, -38, 48, 1],
          ![38, -44, 44, 1], ![40, -32, 50, 2], ![39, -42, 45, 3], ![16, -29, 53, 1],
          ![30, -30, 52, 1], ![33, -34, 50, 1], ![14, -22, 56, 2], ![22, -22, 55, 11],
          ![28, -20, 56, 1], ![48, 48, 48, 48], ![27, -31, 52, 1], ![15, -25, 55, 1],
          ![17, -25, 55, 1], ![30, -39, 48, 1], ![34, -42, 46, 2], ![20, -36, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -42, 46, 1], ![42, -22, 54, 2], ![25, -36, 50, 1], ![26, -34, 51, 1],
          ![33, -33, 51, 3], ![55, -26, 50, 1], ![20, -32, 52, 4], ![25, -45, 45, 1],
          ![18, -26, 55, 1], ![38, -30, 52, 2], ![23, -42, 47, 1], ![18, 0, 63, 9],
          ![19, -35, 51, 1], ![23, -26, 55, 1], ![16, -12, 60, 2], ![22, -31, 53, 1],
          ![20, -24, 56, 1], ![42, -42, 46, 2], ![91, -26, 39, 13], ![17, -27, 55, 1],
          ![26, -31, 53, 1], ![31, -44, 46, 1], ![42, 0, 60, 6], ![22, -27, 55, 1],
          ![36, -34, 51, 1], ![48, -28, 52, 4], ![17, -32, 53, 1], ![30, -26, 55, 1],
          ![22, -32, 53, 1], ![45, -24, 54, 3], ![20, -30, 54, 2], ![27, -27, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![49, 49, 49, 49], ![26, -38, 50, 2], ![27, -32, 53, 1], ![30, -24, 56, 1],
          ![22, -42, 48, 1], ![12, -21, 58, 1], ![40, -40, 48, 4], ![38, -46, 45, 1],
          ![54, -42, 45, 3], ![32, -34, 52, 2], ![41, -44, 46, 1], ![32, -27, 55, 1],
          ![18, -29, 55, 1], ![27, -35, 52, 1], ![4, 0, 64, 2], ![30, -42, 48, 3],
          ![23, -29, 55, 1], ![36, -38, 50, 2], ![30, -35, 52, 1], ![31, -37, 51, 1],
          ![30, -33, 53, 1], ![23, -27, 56, 1], ![30, -26, 56, 2], ![33, -37, 51, 1],
          ![20, -25, 57, 1], ![52, -16, 56, 4], ![39, -36, 51, 3], ![22, -30, 55, 1],
          ![27, -51, 43, 1], ![27, -40, 50, 1], ![24, -40, 50, 2], ![25, -25, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -45, 47, 1], ![6, 6, 66, 6], ![27, -30, 55, 1], ![32, -36, 52, 1],
          ![32, -40, 50, 1], ![23, -37, 52, 1], ![64, -48, 40, 8], ![42, 42, 56, 7],
          ![25, -39, 51, 1], ![34, -40, 50, 2], ![23, -41, 50, 1], ![25, -31, 55, 1],
          ![18, -9, 63, 9], ![28, -41, 50, 1], ![42, -62, 34, 2], ![31, -39, 51, 1],
          ![21, -27, 57, 1], ![32, -28, 56, 2], ![21, -36, 53, 1], ![24, -27, 57, 3],
          ![30, -31, 55, 1], ![35, -30, 55, 1], ![22, -38, 52, 2], ![26, -27, 57, 1],
          ![66, -66, 22, 11], ![20, -20, 60, 4], ![36, -37, 52, 1], ![28, -27, 57, 1],
          ![26, -47, 47, 1], ![31, -36, 53, 1], ![72, -60, 30, 6], ![32, -36, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -20, 60, 1], ![30, -42, 50, 2], ![21, -26, 58, 1], ![22, -26, 58, 1],
          ![45, -33, 53, 1], ![21, -21, 60, 3], ![28, -20, 60, 4], ![36, -26, 57, 1],
          ![33, -27, 57, 1], ![46, -8, 60, 2], ![36, -29, 56, 1], ![53, -35, 51, 1],
          ![12, -22, 60, 1], ![36, -49, 46, 1], ![32, -52, 44, 2], ![20, -38, 53, 1],
          ![51, 51, 51, 51], ![36, -64, 34, 2], ![31, -6, 63, 1], ![21, -19, 61, 1],
          ![20, -30, 57, 1], ![23, -42, 51, 1], ![26, -40, 52, 2], ![39, -27, 57, 3],
          ![28, -42, 51, 1], ![64, -16, 56, 8], ![23, -44, 50, 1], ![32, -40, 52, 1],
          ![28, -44, 50, 1], ![27, -15, 62, 1], ![24, -44, 50, 2], ![42, -46, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -31, 57, 1], ![32, -32, 56, 2], ![63, -42, 42, 21], ![20, -14, 63, 1],
          ![43, -51, 45, 1], ![20, -29, 58, 1], ![20, -24, 60, 4], ![26, -31, 57, 1],
          ![48, -47, 47, 1], ![18, -24, 60, 6], ![32, -41, 52, 1], ![20, -36, 55, 1],
          ![20, -34, 56, 1], ![43, -50, 46, 1], ![46, -34, 54, 2], ![35, -39, 53, 1],
          ![44, -50, 46, 1], ![36, -14, 62, 2], ![20, -25, 60, 1], ![32, -31, 57, 1],
          ![27, -15, 63, 3], ![35, -45, 50, 1], ![18, -20, 62, 2], ![28, -32, 57, 1],
          ![37, -35, 55, 1], ![52, 52, 52, 52], ![19, -35, 56, 1], ![18, -6, 66, 3],
          ![18, -26, 60, 1], ![31, -32, 57, 1], ![44, -44, 50, 2], ![26, -41, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -41, 53, 1], ![32, -52, 46, 2], ![15, -24, 61, 1], ![36, -44, 51, 1],
          ![31, -51, 47, 1], ![26, -31, 58, 1], ![24, -24, 60, 12], ![12, -12, 65, 1],
          ![28, -45, 51, 1], ![98, -28, 42, 14], ![13, -22, 62, 1], ![16, -22, 62, 1],
          ![48, -44, 50, 1], ![27, -18, 63, 9], ![24, -40, 54, 2], ![18, -25, 61, 1],
          ![19, -25, 61, 1], ![44, -60, 40, 2], ![27, -21, 62, 1], ![41, -51, 47, 1],
          ![42, -31, 57, 1], ![47, -41, 52, 1], ![26, -44, 52, 2], ![38, -45, 51, 1],
          ![36, -45, 51, 3], ![32, -36, 56, 4], ![20, -33, 58, 1], ![25, -35, 57, 1],
          ![41, -41, 53, 1], ![28, -37, 56, 1], ![6, 18, 70, 2], ![18, -21, 63, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -21, 63, 1], ![16, -24, 62, 2], ![31, -37, 56, 1], ![53, 53, 53, 53],
          ![15, -15, 65, 1], ![23, -29, 60, 1], ![96, -16, 48, 16], ![22, -36, 57, 1],
          ![22, -40, 55, 1], ![22, -38, 56, 2], ![33, -51, 48, 3], ![40, -54, 46, 1],
          ![31, -47, 51, 1], ![15, -25, 62, 1], ![24, -42, 54, 2], ![26, -44, 53, 1],
          ![50, -44, 51, 1], ![48, -24, 60, 6], ![31, -36, 57, 1], ![30, -34, 58, 1],
          ![26, -46, 52, 1], ![31, -34, 58, 1], ![54, -52, 46, 2], ![38, -47, 51, 1],
          ![23, -41, 55, 1], ![44, -44, 52, 4], ![17, -26, 62, 1], ![28, -41, 55, 1],
          ![30, -30, 60, 3], ![30, -39, 56, 1], ![24, -20, 64, 2], ![36, -46, 52, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -29, 61, 1], ![64, -32, 54, 2], ![27, -50, 50, 1], ![51, -45, 51, 3],
          ![42, -49, 49, 7], ![21, -36, 58, 1], ![48, -44, 52, 4], ![25, -29, 61, 1],
          ![22, -42, 55, 1], ![66, -44, 44, 22], ![27, -42, 55, 1], ![22, -32, 60, 1],
          ![26, -49, 51, 1], ![41, -36, 57, 1], ![54, 54, 54, 54], ![50, -56, 45, 1],
          ![32, -42, 55, 1], ![44, -42, 54, 2], ![41, -34, 58, 1], ![34, -40, 56, 1],
          ![12, -20, 65, 1], ![45, -42, 54, 3], ![22, -28, 62, 2], ![48, -26, 60, 1],
          ![30, -24, 63, 1], ![56, -8, 64, 8], ![17, -26, 63, 1], ![32, -32, 60, 1],
          ![36, -46, 53, 1], ![21, -26, 63, 1], ![32, -48, 52, 2], ![13, -21, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -18, 66, 3], ![16, -24, 64, 2], ![33, -50, 51, 1], ![20, -38, 58, 1],
          ![22, -40, 57, 1], ![25, -40, 57, 1], ![28, -48, 52, 4], ![18, -27, 63, 3],
          ![42, -42, 55, 1], ![24, -42, 56, 2], ![21, -32, 61, 1], ![56, -49, 49, 7],
          ![38, -59, 45, 1], ![17, -30, 62, 1], ![18, -30, 62, 2], ![26, -32, 61, 1],
          ![22, -30, 62, 1], ![36, -52, 50, 2], ![51, -48, 51, 3], ![28, -24, 64, 1],
          ![22, -41, 57, 1], ![22, -35, 60, 1], ![46, -44, 54, 2], ![46, -46, 53, 1],
          ![44, -50, 51, 1], ![72, -72, 24, 12], ![27, -35, 60, 1], ![27, -45, 55, 1],
          ![30, -50, 52, 1], ![22, -31, 62, 1], ![42, -58, 46, 2], ![46, -36, 58, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -29, 63, 1], ![40, -28, 62, 2], ![26, -31, 62, 1], ![20, -36, 60, 1],
          ![39, -51, 51, 3], ![55, -50, 50, 1], ![48, -48, 52, 4], ![28, -42, 57, 1],
          ![26, -44, 56, 1], ![38, -50, 52, 2], ![21, -32, 62, 1], ![24, -42, 57, 3],
          ![38, -32, 61, 1], ![27, -51, 52, 1], ![52, -44, 54, 2], ![26, -32, 62, 1],
          ![40, -45, 55, 1], ![22, -22, 66, 2], ![33, -46, 55, 1], ![31, -29, 63, 1],
          ![19, -35, 61, 1], ![27, -41, 58, 1], ![30, -36, 60, 6], ![34, -60, 46, 1],
          ![42, -26, 63, 1], ![24, -28, 64, 4], ![28, -45, 56, 1], ![17, -31, 63, 1],
          ![18, -26, 65, 1], ![33, -48, 54, 3], ![60, -50, 50, 2], ![36, -34, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -52, 52, 1], ![56, -44, 54, 2], ![33, -24, 65, 1], ![22, -42, 58, 1],
          ![27, -31, 63, 1], ![27, -42, 58, 1], ![56, 56, 56, 56], ![34, -35, 61, 1],
          ![45, -27, 63, 3], ![10, -12, 70, 2], ![33, -44, 55, 11], ![22, -32, 63, 1],
          ![31, -51, 53, 1], ![28, -29, 64, 1], ![34, -22, 66, 2], ![72, -54, 45, 9],
          ![18, -22, 67, 1], ![46, -30, 62, 2], ![23, -39, 60, 1], ![23, -37, 61, 1],
          ![27, -27, 65, 1], ![69, -46, 46, 23], ![36, -38, 60, 2], ![102, -17, 51, 17],
          ![20, -33, 63, 1], ![20, -20, 68, 4], ![54, -33, 60, 3], ![32, -32, 63, 1],
          ![25, -33, 63, 1], ![27, -52, 53, 1], ![20, -26, 66, 2], ![32, -52, 53, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -27, 65, 1], ![36, -24, 66, 6], ![15, -5, 72, 1], ![42, -42, 58, 1],
          ![26, -26, 65, 13], ![25, -44, 58, 1], ![28, -20, 68, 4], ![26, -36, 62, 1],
          ![30, -40, 60, 1], ![30, -40, 60, 2], ![25, -34, 63, 1], ![26, -34, 63, 1],
          ![39, -63, 45, 3], ![49, 0, 70, 7], ![24, -32, 64, 2], ![12, -22, 68, 1],
          ![35, -33, 63, 1], ![44, -50, 54, 2], ![23, -41, 60, 1], ![57, 57, 57, 57],
          ![26, -39, 61, 1], ![28, -41, 60, 1], ![46, -38, 60, 2], ![22, -25, 67, 1],
          ![18, -12, 71, 1], ![48, 48, 64, 8], ![35, -50, 55, 1], ![28, -47, 57, 1],
          ![40, -44, 58, 1], ![31, -37, 62, 1], ![42, -66, 42, 6], ![30, -30, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -47, 57, 1], ![32, -52, 54, 2], ![23, -40, 61, 1], ![25, -31, 65, 1],
          ![30, -54, 53, 1], ![33, -18, 69, 3], ![40, -60, 48, 4], ![18, -34, 64, 1],
          ![26, -46, 58, 1], ![22, -34, 64, 2], ![41, -36, 62, 1], ![16, -27, 67, 1],
          ![18, -27, 67, 1], ![33, -40, 61, 1], ![32, -38, 62, 2], ![28, -34, 64, 1],
          ![72, -18, 63, 9], ![20, 0, 74, 2], ![19, -30, 66, 1], ![36, -46, 58, 1],
          ![22, -37, 63, 1], ![23, -30, 66, 1], ![32, -34, 64, 2], ![54, -30, 63, 3],
          ![27, -37, 63, 1], ![48, -40, 60, 4], ![27, -47, 58, 1], ![32, -52, 55, 1],
          ![43, -51, 55, 1], ![43, -59, 50, 1], ![52, -34, 62, 2], ![46, -47, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -37, 63, 1], ![58, 58, 58, 58], ![39, -36, 63, 3], ![20, -38, 63, 1],
          ![26, -42, 61, 1], ![25, -38, 63, 1], ![40, -56, 52, 4], ![38, -34, 64, 1],
          ![7, 7, 77, 7], ![42, -42, 60, 6], ![13, -24, 69, 1], ![30, -38, 63, 1],
          ![32, -40, 62, 1], ![25, -20, 70, 1], ![52, -52, 54, 2], ![36, -56, 53, 1],
          ![36, -59, 51, 1], ![24, -32, 66, 2], ![35, -40, 62, 1], ![21, -39, 63, 1],
          ![66, -48, 54, 3], ![27, -41, 62, 1], ![30, -20, 70, 2], ![28, -32, 66, 1],
          ![20, -35, 65, 1], ![20, -16, 72, 4], ![31, -41, 62, 1], ![30, -24, 69, 3],
          ![31, -39, 63, 1], ![27, -30, 67, 1], ![32, -52, 56, 2], ![40, -40, 62, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -54, 55, 1], ![26, -22, 70, 2], ![33, -54, 55, 1], ![21, -31, 67, 1],
          ![27, -51, 57, 1], ![25, -44, 61, 1], ![72, -48, 48, 24], ![20, -36, 65, 1],
          ![38, -54, 55, 1], ![38, -10, 72, 2], ![25, -36, 65, 1], ![20, -34, 66, 1],
          ![42, -57, 53, 1], ![33, -33, 66, 3], ![24, -34, 66, 2], ![84, -70, 35, 7],
          ![59, 59, 59, 59], ![44, -52, 56, 2], ![43, -54, 55, 1], ![36, -42, 62, 1],
          ![22, -41, 63, 1], ![23, -39, 64, 1], ![22, -18, 72, 2], ![22, -37, 65, 1],
          ![36, 9, 75, 3], ![48, -24, 68, 4], ![19, -35, 66, 1], ![22, 0, 77, 11],
          ![40, -46, 60, 1], ![20, -25, 70, 1], ![34, -34, 66, 2], ![30, -27, 69, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -31, 67, 1], ![56, -54, 54, 2], ![35, -34, 66, 1], ![32, -37, 65, 1],
          ![36, -54, 56, 1], ![31, -51, 58, 1], ![52, -44, 60, 4], ![38, -45, 61, 1],
          ![30, -56, 55, 1], ![26, -44, 62, 2], ![33, -57, 54, 3], ![78, -78, 26, 13],
          ![18, -29, 69, 1], ![27, -31, 68, 1], ![32, -44, 62, 2], ![37, -37, 65, 1],
          ![23, -29, 69, 1], ![108, -18, 54, 18], ![42, -47, 60, 1], ![38, -32, 67, 1],
          ![46, -52, 57, 1], ![34, -55, 56, 1], ![44, -54, 56, 2], ![23, -39, 65, 1],
          ![28, -29, 69, 1], ![112, -32, 48, 16], ![23, -37, 66, 1], ![28, -47, 61, 1],
          ![54, -72, 42, 3], ![32, -45, 62, 1], ![44, -34, 66, 2], ![18, -25, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -35, 67, 1], ![16, -28, 70, 2], ![20, -33, 68, 1], ![96, -63, 39, 3],
          ![33, -29, 69, 1], ![47, -51, 58, 1], ![44, -16, 72, 4], ![22, -40, 65, 1],
          ![26, -44, 63, 1], ![24, -42, 64, 2], ![21, -28, 70, 7], ![30, -44, 63, 1],
          ![36, -62, 52, 1], ![31, -46, 62, 1], ![48, -72, 42, 6], ![38, -39, 65, 1],
          ![26, -36, 67, 1], ![30, -38, 66, 2], ![35, -65, 50, 1], ![32, -55, 57, 1],
          ![32, -50, 60, 1], ![63, -36, 63, 3], ![30, -50, 60, 2], ![17, -21, 73, 1],
          ![23, -41, 65, 1], ![32, -56, 56, 4], ![35, -33, 68, 1], ![28, -41, 65, 1],
          ![21, -37, 67, 1], ![17, -30, 70, 1], ![20, -30, 70, 2], ![26, -49, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -45, 63, 3], ![24, -30, 70, 2], ![31, -39, 66, 1], ![36, -54, 58, 1],
          ![40, -40, 65, 1], ![30, -51, 60, 1], ![72, -68, 44, 4], ![21, -33, 69, 3],
          ![36, -49, 61, 1], ![54, -72, 44, 2], ![23, -40, 66, 1], ![26, -46, 63, 1],
          ![72, -60, 50, 1], ![52, -65, 50, 1], ![42, -38, 66, 2], ![16, -26, 72, 1],
          ![61, 61, 61, 61], ![28, -28, 70, 14], ![63, -9, 72, 9], ![26, -36, 68, 1],
          ![18, -34, 69, 1], ![33, -40, 66, 1], ![32, -58, 56, 2], ![34, -50, 61, 1],
          ![46, -54, 58, 1], ![36, -48, 60, 12], ![17, -32, 70, 1], ![38, -44, 64, 1],
          ![22, -11, 77, 11], ![18, -27, 72, 1], ![36, -64, 52, 2], ![50, -50, 60, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![48, -65, 51, 1], ![36, -52, 60, 2], ![19, -30, 71, 1], ![40, -63, 53, 1],
          ![24, -18, 75, 3], ![23, -30, 71, 1], ![48, -56, 56, 8], ![32, -56, 58, 1],
          ![43, -37, 67, 1], ![10, -16, 76, 2], ![19, -15, 76, 1], ![39, -57, 57, 3],
          ![32, -32, 70, 1], ![46, -39, 66, 1], ![24, -42, 66, 2], ![20, -38, 68, 1],
          ![48, -41, 65, 1], ![20, -16, 76, 2], ![31, -42, 66, 1], ![30, -40, 67, 1],
          ![16, -26, 73, 1], ![33, -42, 66, 1], ![66, -66, 48, 6], ![30, -38, 68, 1],
          ![18, -34, 70, 1], ![48, -64, 52, 4], ![31, -52, 61, 1], ![36, -42, 66, 1],
          ![53, -29, 69, 1], ![75, -60, 51, 3], ![36, -50, 62, 2], ![26, -41, 67, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -41, 67, 1], ![62, 62, 62, 62], ![26, -39, 68, 1], ![32, -45, 65, 1],
          ![30, -49, 63, 1], ![51, -46, 63, 1], ![32, -16, 76, 4], ![20, -30, 72, 1],
          ![36, -36, 69, 3], ![26, -24, 74, 2], ![33, -34, 70, 1], ![36, -49, 63, 1],
          ![56, -28, 70, 7], ![27, -35, 70, 1], ![64, -34, 66, 2], ![54, -57, 57, 3],
          ![26, -42, 67, 1], ![24, -44, 66, 2], ![30, -35, 70, 1], ![40, -49, 63, 1],
          ![40, -24, 73, 1], ![31, -42, 67, 1], ![44, -54, 60, 2], ![20, -36, 70, 1],
          ![40, -58, 58, 1], ![64, -56, 56, 8], ![48, -63, 54, 3], ![36, -32, 71, 1],
          ![36, -44, 66, 1], ![21, -34, 71, 1], ![56, -44, 64, 2], ![38, -46, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![44, -30, 71, 1], ![48, -42, 66, 6], ![28, -45, 66, 1], ![18, -32, 72, 1],
          ![23, -39, 69, 1], ![28, -49, 64, 1], ![20, -32, 72, 4], ![36, -62, 56, 1],
          ![28, -39, 69, 1], ![38, -30, 72, 2], ![32, -41, 68, 1], ![32, -51, 63, 1],
          ![30, -39, 69, 3], ![43, -75, 46, 1], ![60, -52, 60, 2], ![60, -64, 53, 1],
          ![36, -51, 63, 1], ![44, -44, 66, 2], ![36, -41, 68, 1], ![63, 63, 63, 63],
          ![114, -19, 57, 19], ![45, -44, 66, 1], ![22, -22, 76, 2], ![34, -55, 61, 1],
          ![28, -17, 77, 1], ![32, -56, 60, 4], ![25, -14, 78, 1], ![21, -31, 73, 1],
          ![22, -31, 73, 1], ![32, -57, 60, 1], ![78, -30, 66, 6], ![34, -35, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -26, 75, 1], ![56, -64, 54, 2], ![44, -45, 66, 1], ![40, -34, 71, 1],
          ![25, -45, 67, 1], ![45, -45, 66, 3], ![40, -32, 72, 4], ![30, -45, 67, 1],
          ![28, -49, 65, 1], ![40, -50, 64, 2], ![51, -39, 68, 1], ![16, -24, 76, 1],
          ![21, -37, 71, 1], ![48, -49, 64, 1], ![16, -18, 78, 2], ![26, -37, 71, 1],
          ![24, -27, 75, 3], ![20, -30, 74, 2], ![119, -34, 51, 17], ![48, -55, 61, 1],
          ![38, -49, 65, 1], ![47, -57, 60, 1], ![78, -52, 52, 26], ![69, -57, 57, 3],
          ![20, -33, 73, 1], ![52, -56, 60, 4], ![25, -40, 70, 1], ![32, -46, 67, 1],
          ![30, -50, 65, 1], ![47, -72, 50, 1], ![32, -48, 66, 2], ![30, -40, 70, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![43, -49, 65, 1], ![44, -64, 56, 2], ![33, -48, 66, 3], ![36, -44, 68, 1],
          ![38, -57, 61, 1], ![31, -54, 63, 1], ![64, 64, 64, 64], ![20, -34, 73, 1],
          ![36, -69, 53, 1], ![18, 6, 84, 6], ![23, -41, 70, 1], ![58, -56, 60, 1],
          ![31, -47, 67, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Witnesses :
    Fin 52 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block051Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079_checked :
    ∀ b : Fin 52,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Block051_checked

/-- The checked finite certificate for representative 079. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative079_checked

/-- Escalation code for representative 080. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 3, 7)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 080. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 0, 1], ![4, 0, 0, 2], ![2, 1, 3, 1], ![6, 0, 0, 3], ![3, 4, 3, 1],
          ![7, -5, 0, 1], ![8, 0, 0, 4], ![5, 0, 5, 1], ![4, -4, 4, 1], ![4, 2, 6, 2],
          ![5, -7, 2, 1], ![7, 6, 3, 1], ![3, 0, 7, 1], ![7, -5, 5, 1], ![12, 0, 0, 6],
          ![-1, 8, 7, 1], ![4, 0, 8, 1], ![6, 8, 6, 2], ![0, 3, 9, 1], ![14, 0, 0, 7],
          ![5, 8, 7, 1], ![6, 3, 9, 3], ![14, -10, 0, 2], ![-2, 6, 10, 1], ![2, 0, 10, 1],
          ![16, 0, 0, 8], ![5, -1, 10, 1], ![12, -4, 8, 1], ![9, -4, 9, 1],
          ![8, -11, 5, 1], ![10, 0, 10, 2], ![8, 6, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 080. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, 0, 0, 9], ![8, -8, 8, 2], ![7, -9, 8, 1], ![4, 0, 12, 1], ![8, -6, 10, 1],
          ![12, -9, 8, 1], ![8, 4, 12, 4], ![9, 12, 9, 3], ![22, -12, 0, 1],
          ![10, -14, 4, 2], ![3, -1, 13, 1], ![8, -4, 12, 1], ![17, 4, 9, 1],
          ![8, -5, 12, 1], ![14, 12, 6, 2], ![4, 6, 14, 1], ![22, 0, 0, 11],
          ![6, 0, 14, 2], ![21, -15, 0, 3], ![13, -14, 7, 1], ![3, 4, 15, 1],
          ![3, 1, 15, 1], ![14, -10, 10, 2], ![5, 0, 15, 1], ![23, -10, 7, 1],
          ![24, 0, 0, 12], ![15, -7, 12, 1], ![9, -14, 9, 1], ![6, -6, 14, 1],
          ![14, -15, 8, 1], ![-2, 16, 14, 2], ![17, -4, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 080. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -16, 8, 1], ![8, 0, 16, 2], ![12, -9, 13, 1], ![26, 0, 0, 13], ![15, 0, 15, 3],
          ![19, -5, 13, 1], ![12, 16, 12, 4], ![16, -6, 14, 1], ![14, -12, 12, 1],
          ![0, 6, 18, 2], ![13, -11, 13, 1], ![12, -12, 12, 3], ![4, 6, 18, 1],
          ![15, -13, 12, 1], ![28, 0, 0, 14], ![23, 0, 13, 1], ![19, -10, 13, 1],
          ![10, 16, 14, 2], ![8, -5, 17, 1], ![10, -12, 14, 1], ![-2, 14, 18, 1],
          ![14, -15, 12, 1], ![12, 6, 18, 6], ![7, 4, 19, 1], ![15, -10, 15, 1],
          ![28, -20, 0, 4], ![9, -15, 13, 1], ![5, -2, 19, 1], ![15, 8, 17, 1],
          ![15, -21, 6, 3], ![-4, 12, 20, 2], ![10, -6, 18, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 080. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 20, 1], ![4, 0, 20, 2], ![3, -1, 20, 1], ![9, -10, 17, 1], ![2, -2, 20, 1],
          ![8, -1, 20, 1], ![32, 0, 0, 16], ![29, 0, 13, 1], ![21, 18, 9, 3],
          ![10, -2, 20, 2], ![10, -15, 15, 1], ![8, -4, 20, 1], ![8, -10, 18, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 080. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Witnesses :
    Fin 4 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block003Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080_checked :
    ∀ b : Fin 4,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Block003_checked

/-- The checked finite certificate for representative 080. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative080_checked

/-- Escalation code for representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 3, 8)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 0, 1], ![4, 0, 0, 2], ![4, -1, 2, 1], ![6, 0, 0, 3], ![4, -2, 3, 1],
          ![4, -1, 4, 1], ![8, 0, 0, 4], ![3, -1, 5, 1], ![2, -2, 5, 1], ![8, -2, 4, 2],
          ![4, -5, 4, 1], ![4, -2, 6, 1], ![4, -6, 4, 1], ![6, -3, 6, 1], ![12, 0, 0, 6],
          ![2, 2, 8, 1], ![2, 0, 8, 1], ![8, -4, 6, 2], ![5, -6, 6, 1], ![14, 0, 0, 7],
          ![8, 2, 8, 1], ![12, -3, 6, 3], ![8, -2, 8, 2], ![6, -8, 6, 1], ![3, -3, 9, 1],
          ![16, 0, 0, 8], ![3, -1, 10, 1], ![2, -2, 10, 1], ![4, -5, 9, 1],
          ![7, -2, 10, 1], ![6, -2, 10, 2], ![3, -1, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, 0, 0, 9], ![4, -4, 10, 2], ![7, -5, 10, 1], ![6, -3, 11, 1], ![20, -10, 3, 1],
          ![4, -1, 12, 1], ![16, -4, 8, 4], ![12, -6, 9, 3], ![12, -8, 9, 1],
          ![8, -10, 8, 2], ![13, -6, 10, 1], ![8, -10, 9, 1], ![5, -7, 11, 1],
          ![8, -9, 10, 1], ![8, -4, 12, 2], ![4, -6, 12, 1], ![22, 0, 0, 11],
          ![8, -12, 8, 2], ![12, -3, 12, 3], ![5, -5, 13, 1], ![7, -5, 13, 1],
          ![3, -3, 14, 1], ![12, -6, 12, 2], ![8, -13, 9, 1], ![14, -2, 13, 1],
          ![24, 0, 0, 12], ![4, -5, 14, 1], ![10, -11, 11, 1], ![8, -1, 15, 1],
          ![4, 3, 16, 1], ![4, 4, 16, 2], ![10, -12, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -8, 13, 1], ![4, 0, 16, 2], ![11, -18, 6, 1], ![26, 0, 0, 13], ![9, -3, 15, 3],
          ![6, -3, 16, 1], ![16, -8, 12, 4], ![10, -6, 15, 1], ![7, -7, 15, 1],
          ![10, -12, 12, 2], ![15, -10, 13, 1], ![6, -6, 15, 3], ![12, -7, 15, 1],
          ![13, -16, 10, 1], ![28, 0, 0, 14], ![8, -9, 15, 1], ![14, -12, 13, 1],
          ![16, 4, 16, 2], ![10, -7, 16, 1], ![6, -8, 16, 1], ![10, -10, 15, 1],
          ![3, -3, 18, 1], ![24, -6, 12, 6], ![8, -11, 15, 1], ![10, -11, 15, 1],
          ![16, -4, 16, 4], ![12, -13, 14, 1], ![10, -15, 13, 1], ![12, -15, 13, 1],
          ![12, -15, 12, 3], ![12, -16, 12, 2], ![14, -18, 11, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, -3, 19, 1], ![6, -6, 18, 2], ![18, -19, 10, 1], ![24, -12, 13, 1],
          ![4, -5, 19, 1], ![7, -8, 18, 1], ![32, 0, 0, 16], ![4, -6, 19, 1],
          ![12, -6, 18, 3], ![6, -2, 20, 2], ![11, -13, 16, 1], ![10, -15, 15, 1],
          ![12, -15, 15, 1], ![7, -10, 18, 1], ![4, -4, 20, 2], ![12, -18, 12, 3],
          ![12, -10, 18, 1], ![8, -10, 18, 2], ![13, -16, 15, 1], ![34, 0, 0, 17],
          ![10, -6, 20, 1], ![28, -7, 14, 7], ![14, -4, 20, 2], ![8, -10, 19, 1],
          ![11, -3, 21, 1], ![12, -4, 20, 4], ![18, -9, 18, 3], ![17, -17, 15, 1],
          ![9, -11, 19, 1], ![8, -9, 20, 1], ![6, -2, 22, 2], ![5, -7, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -11, 19, 1], ![36, 0, 0, 18], ![15, -17, 16, 1], ![6, -8, 21, 1],
          ![12, -10, 20, 1], ![15, -6, 21, 1], ![8, -8, 20, 4], ![12, -13, 19, 1],
          ![13, -13, 19, 1], ![14, -10, 20, 2], ![15, -15, 18, 1], ![18, -6, 21, 1],
          ![6, 6, 24, 3], ![17, -20, 15, 1], ![12, -6, 22, 2], ![7, -5, 23, 1],
          ![38, 0, 0, 19], ![40, -20, 6, 2], ![17, -22, 14, 1], ![6, 0, 24, 3],
          ![13, -11, 21, 1], ![15, -17, 18, 1], ![8, -2, 24, 2], ![9, -7, 23, 1],
          ![10, -7, 23, 1], ![32, -8, 16, 8], ![7, -8, 23, 1], ![9, -13, 21, 1],
          ![11, -13, 21, 1], ![17, -18, 18, 1], ![24, -12, 18, 6], ![20, -11, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -25, 13, 1], ![24, -16, 18, 2], ![7, -7, 24, 1], ![20, -12, 21, 1],
          ![12, -18, 19, 1], ![15, -18, 18, 3], ![16, -20, 16, 4], ![12, -20, 18, 1],
          ![18, -16, 20, 1], ![26, -12, 20, 2], ![5, -6, 25, 1], ![8, -6, 25, 1],
          ![12, -5, 25, 1], ![9, -12, 23, 1], ![16, -20, 18, 2], ![8, -10, 24, 1],
          ![42, 0, 0, 21], ![10, -14, 22, 2], ![13, -20, 19, 1], ![10, -17, 21, 1],
          ![12, -13, 23, 1], ![15, -1, 26, 1], ![16, -18, 20, 2], ![24, 6, 24, 3],
          ![8, -6, 26, 1], ![16, -8, 24, 4], ![11, -18, 21, 1], ![14, -18, 21, 1],
          ![20, -17, 21, 1], ![10, -7, 26, 1], ![8, -12, 24, 2], ![12, -15, 23, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -1, 27, 1], ![44, 0, 0, 22], ![36, -9, 18, 9], ![20, -20, 20, 1],
          ![13, -11, 25, 1], ![15, -21, 20, 1], ![16, -24, 16, 4], ![31, -13, 21, 1],
          ![12, -12, 25, 1], ![24, -6, 24, 6], ![20, -21, 20, 1], ![10, -17, 23, 1],
          ![12, -22, 20, 1], ![14, -15, 24, 1], ![10, -10, 26, 2], ![20, -11, 25, 1],
          ![13, -21, 21, 1], ![14, -10, 26, 2], ![18, -15, 24, 1], ![46, 0, 0, 23],
          ![18, -24, 18, 3], ![19, -30, 14, 1], ![6, -6, 28, 2], ![28, -14, 21, 7],
          ![10, -15, 25, 1], ![24, -12, 24, 4], ![11, -13, 26, 1], ![9, -9, 27, 3],
          ![9, -11, 27, 1], ![14, -7, 28, 1], ![16, -26, 18, 2], ![12, -18, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -23, 21, 1], ![28, -4, 26, 2], ![15, -20, 23, 1], ![19, -23, 21, 1],
          ![18, -18, 24, 1], ![15, -25, 20, 1], ![48, 0, 0, 24], ![12, -10, 28, 1],
          ![20, -16, 25, 1], ![8, -10, 28, 2], ![17, -28, 18, 1], ![30, -21, 21, 1],
          ![10, -16, 26, 1], ![9, -3, 30, 3], ![20, -22, 22, 2], ![18, -26, 20, 1],
          ![10, -12, 28, 1], ![16, -2, 30, 2], ![19, -6, 29, 1], ![8, -10, 29, 1],
          ![13, -19, 25, 1], ![8, -13, 28, 1], ![8, 6, 32, 2], ![28, -28, 18, 1],
          ![6, -6, 30, 3], ![8, 8, 32, 4], ![9, -16, 27, 1], ![12, -20, 25, 1],
          ![14, -16, 27, 1], ![8, -9, 30, 1], ![20, -24, 22, 2], ![12, -15, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -12, 29, 1], ![24, -16, 26, 2], ![10, -15, 28, 1], ![13, -21, 25, 1],
          ![8, -13, 29, 1], ![15, -15, 28, 1], ![8, 0, 32, 4], ![6, -8, 31, 1],
          ![2, 0, 33, 1], ![22, -36, 12, 2], ![21, -6, 30, 3], ![12, -22, 25, 1],
          ![24, -16, 27, 1], ![7, -12, 30, 1], ![52, 0, 0, 26], ![12, -12, 30, 1],
          ![22, -25, 23, 1], ![18, -6, 30, 6], ![28, -7, 28, 7], ![14, -15, 29, 1],
          ![8, -3, 33, 1], ![17, -12, 30, 1], ![12, -6, 32, 2], ![12, -18, 28, 1],
          ![10, -11, 31, 1], ![32, -16, 24, 8], ![15, -22, 26, 1], ![42, -12, 24, 1],
          ![9, -3, 33, 3], ![9, -12, 31, 1], ![20, -12, 30, 2], ![12, -17, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -21, 27, 1], ![14, -14, 30, 2], ![44, -11, 22, 11], ![54, 0, 0, 27],
          ![11, -13, 31, 1], ![19, -23, 26, 1], ![20, -24, 24, 4], ![10, -16, 30, 1],
          ![8, -8, 33, 1], ![30, -20, 26, 2], ![15, -16, 30, 1], ![18, -18, 29, 1],
          ![24, -21, 27, 1], ![27, -12, 30, 1], ![12, -12, 30, 6], ![28, -15, 29, 1],
          ![18, -26, 25, 1], ![24, -14, 30, 2], ![7, -10, 33, 1], ![10, -10, 33, 1],
          ![27, -25, 25, 1], ![21, -15, 30, 3], ![26, -32, 20, 2], ![10, -16, 31, 1],
          ![22, -28, 24, 1], ![56, 0, 0, 28], ![15, -16, 31, 1], ![5, -5, 35, 1],
          ![20, -22, 28, 1], ![15, -26, 26, 1], ![16, -18, 30, 2], ![18, -34, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -9, 33, 3], ![28, -24, 26, 2], ![18, -23, 28, 1], ![8, -10, 34, 1],
          ![8, -13, 33, 1], ![6, -3, 36, 1], ![32, 8, 32, 4], ![60, -30, 9, 3],
          ![14, -10, 34, 1], ![20, -14, 32, 2], ![23, -19, 30, 1], ![17, -13, 33, 1],
          ![14, -26, 27, 1], ![14, -11, 34, 1], ![12, -16, 32, 2], ![13, -23, 29, 1],
          ![58, 0, 0, 29], ![20, -20, 30, 2], ![12, -3, 36, 3], ![13, -9, 35, 1],
          ![24, -26, 27, 1], ![8, -13, 34, 1], ![6, -6, 36, 2], ![17, -15, 33, 1],
          ![23, -23, 29, 1], ![48, -12, 24, 12], ![27, -20, 30, 1], ![10, -11, 35, 1],
          ![20, -15, 33, 1], ![25, -30, 25, 1], ![16, -22, 30, 2], ![15, -21, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -17, 33, 1], ![20, -22, 30, 2], ![23, -1, 36, 1], ![18, -25, 29, 1],
          ![36, -18, 27, 9], ![15, -27, 28, 1], ![32, -8, 32, 8], ![14, -22, 31, 1],
          ![12, -18, 33, 1], ![24, -26, 28, 2], ![9, -16, 34, 1], ![36, -24, 27, 3],
          ![14, -16, 34, 1], ![19, -26, 29, 1], ![20, -30, 26, 2], ![20, -37, 21, 1],
          ![14, -23, 31, 1], ![24, -30, 26, 2], ![15, -25, 30, 1], ![19, -23, 31, 1],
          ![21, -7, 35, 7], ![20, -25, 30, 1], ![24, -30, 24, 6], ![33, -31, 25, 1],
          ![12, -20, 33, 1], ![24, -32, 24, 4], ![13, -18, 34, 1], ![3, -3, 39, 1],
          ![10, -16, 35, 1], ![39, -18, 30, 3], ![28, -36, 22, 2], ![9, -11, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![62, 0, 0, 31], ![14, -6, 38, 2], ![23, -26, 30, 1], ![22, -28, 29, 1],
          ![12, -17, 35, 1], ![25, -26, 30, 1], ![12, -12, 36, 4], ![22, -30, 28, 1],
          ![24, -30, 27, 3], ![36, -38, 20, 2], ![13, -20, 34, 1], ![28, -26, 30, 1],
          ![29, -31, 27, 1], ![19, -22, 33, 1], ![48, -24, 26, 2], ![15, -21, 33, 3],
          ![22, -17, 35, 1], ![8, -10, 38, 2], ![27, -27, 30, 1], ![28, -18, 34, 1],
          ![13, -19, 35, 1], ![52, -13, 26, 13], ![14, -16, 36, 2], ![24, -20, 34, 1],
          ![19, -27, 31, 1], ![64, 0, 0, 32], ![24, -27, 30, 3], ![14, -14, 35, 7],
          ![12, -20, 35, 1], ![15, -20, 35, 1], ![8, -12, 38, 2], ![14, -18, 36, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -31, 29, 1], ![24, -12, 36, 6], ![19, -28, 31, 1], ![14, -16, 37, 1],
          ![24, -31, 29, 1], ![17, -30, 30, 1], ![12, -4, 40, 4], ![24, -28, 31, 1],
          ![18, -21, 35, 1], ![22, -26, 32, 2], ![33, -16, 35, 1], ![22, -25, 33, 1],
          ![12, -18, 36, 3], ![10, -15, 38, 1], ![20, -30, 30, 2], ![23, -21, 35, 1],
          ![25, -25, 33, 1], ![24, -30, 30, 2], ![23, -13, 38, 1], ![66, 0, 0, 33],
          ![12, -13, 39, 1], ![27, -23, 34, 1], ![14, -20, 36, 2], ![9, -7, 41, 1],
          ![22, -33, 29, 1], ![8, -8, 40, 4], ![19, -25, 34, 1], ![19, -27, 33, 1],
          ![20, -27, 33, 1], ![20, -21, 36, 1], ![24, -36, 24, 6], ![28, -33, 29, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -21, 35, 1], ![24, -20, 36, 2], ![23, -21, 36, 1], ![14, -15, 39, 1],
          ![36, -28, 31, 1], ![36, -9, 36, 9], ![16, -20, 36, 4], ![25, -31, 31, 1],
          ![22, -28, 33, 1], ![26, -32, 30, 2], ![14, -23, 36, 1], ![14, -21, 37, 1],
          ![24, -22, 36, 1], ![19, -23, 36, 1], ![68, 0, 0, 34], ![19, -21, 37, 1],
          ![15, -15, 39, 3], ![20, -12, 40, 2], ![25, -32, 31, 1], ![18, -34, 30, 1],
          ![24, -15, 39, 1], ![10, -15, 40, 1], ![56, -14, 28, 14], ![21, -15, 39, 3],
          ![14, -12, 41, 1], ![28, -8, 40, 4], ![17, -30, 33, 1], ![20, -30, 33, 1],
          ![20, -20, 38, 1], ![31, 2, 41, 1], ![16, -20, 38, 2], ![17, -27, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -25, 35, 1], ![22, -6, 42, 2], ![9, -9, 42, 3], ![22, -27, 35, 1],
          ![22, -18, 39, 1], ![12, -17, 40, 1], ![24, -8, 40, 8], ![31, -33, 31, 1],
          ![14, -22, 38, 1], ![36, -18, 36, 6], ![13, -20, 39, 1], ![27, -27, 35, 1],
          ![20, -36, 30, 1], ![19, -30, 34, 1], ![34, -34, 30, 2], ![35, -25, 35, 1],
          ![19, -7, 43, 1], ![18, -22, 38, 2], ![15, -27, 36, 1], ![14, -21, 39, 1],
          ![24, -39, 27, 3], ![23, -20, 39, 1], ![16, -18, 40, 2], ![19, -21, 39, 1],
          ![18, -16, 41, 1], ![12, -4, 44, 4], ![18, -19, 40, 1], ![42, -6, 39, 3],
          ![12, -22, 39, 1], ![28, -35, 28, 7], ![10, -14, 42, 2], ![23, -33, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -38, 29, 1], ![28, -22, 38, 2], ![11, -18, 41, 1], ![14, -18, 41, 1],
          ![22, -22, 39, 1], ![15, -25, 38, 1], ![72, 0, 0, 36], ![17, -23, 39, 1],
          ![18, -23, 39, 1], ![30, -34, 32, 2], ![19, -12, 43, 1], ![18, -31, 35, 1],
          ![20, -31, 35, 1], ![12, -15, 42, 3], ![12, -16, 42, 2], ![30, -30, 35, 1],
          ![33, -33, 33, 1], ![24, -20, 40, 2], ![23, -33, 34, 1], ![30, -37, 31, 1],
          ![44, -22, 33, 11], ![43, -28, 34, 1], ![30, -12, 42, 2], ![8, -9, 45, 1],
          ![30, -33, 33, 3], ![16, -16, 40, 8], ![15, -27, 38, 1], ![18, -25, 39, 1],
          ![19, -25, 39, 1], ![12, -13, 44, 1], ![24, -26, 38, 2], ![24, -3, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -21, 41, 1], ![26, -26, 38, 2], ![23, -31, 36, 1], ![74, 0, 0, 37],
          ![14, -26, 39, 1], ![17, -28, 38, 1], ![28, -20, 40, 4], ![15, -17, 43, 1],
          ![49, -33, 31, 1], ![30, -30, 36, 2], ![12, 9, 48, 3], ![20, -32, 36, 1],
          ![24, -26, 39, 1], ![14, -15, 44, 1], ![36, -12, 42, 2], ![17, -27, 39, 1],
          ![14, -23, 41, 1], ![12, 12, 48, 6], ![20, -25, 40, 1], ![19, -31, 37, 1],
          ![40, -42, 28, 1], ![19, -36, 34, 1], ![34, -40, 30, 2], ![24, -31, 37, 1],
          ![28, -14, 42, 7], ![24, -12, 44, 4], ![17, -28, 39, 1], ![27, -27, 39, 1],
          ![30, -36, 33, 3], ![27, -25, 40, 1], ![14, -10, 46, 2], ![12, -20, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -22, 41, 1], ![76, 0, 0, 38], ![17, -20, 43, 1], ![36, -24, 39, 3],
          ![12, -18, 44, 1], ![27, -30, 38, 1], ![80, -40, 12, 4], ![28, -28, 39, 1],
          ![32, -38, 33, 1], ![34, -44, 28, 2], ![23, -36, 35, 1], ![30, -30, 38, 1],
          ![20, -15, 45, 1], ![19, -12, 46, 1], ![12, 0, 48, 6], ![28, -36, 35, 1],
          ![18, -26, 41, 1], ![26, -22, 42, 2], ![36, -33, 36, 1], ![20, -16, 45, 1],
          ![20, -32, 38, 1], ![33, -54, 18, 3], ![30, -34, 36, 2], ![24, -32, 38, 1],
          ![22, -40, 33, 1], ![16, -4, 48, 4], ![23, -44, 30, 1], ![19, -27, 41, 1],
          ![13, -23, 43, 1], ![33, -38, 34, 1], ![18, -14, 46, 2], ![28, -42, 28, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![78, 0, 0, 39], ![20, -14, 46, 2], ![23, -33, 38, 1], ![22, -23, 43, 1],
          ![13, -19, 45, 1], ![55, -36, 31, 1], ![64, -16, 32, 16], ![27, -9, 45, 9],
          ![18, -19, 45, 1], ![14, -16, 46, 2], ![20, -37, 36, 1], ![24, -28, 41, 1],
          ![24, -40, 34, 1], ![35, -32, 38, 1], ![18, -26, 42, 2], ![28, -23, 43, 1],
          ![23, -19, 45, 1], ![22, -26, 42, 2], ![18, -9, 48, 3], ![14, -18, 46, 1],
          ![20, -25, 43, 1], ![18, -23, 44, 1], ![34, -36, 36, 2], ![15, -21, 45, 1],
          ![34, -27, 41, 1], ![48, -24, 36, 12], ![22, -35, 38, 1], ![25, -25, 43, 1],
          ![20, -21, 45, 1], ![35, -37, 36, 1], ![40, -22, 42, 2], ![27, -25, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -22, 45, 1], ![34, -50, 26, 2], ![17, -22, 45, 1], ![34, -36, 37, 1],
          ![30, -18, 45, 3], ![39, -40, 34, 1], ![48, -32, 36, 4], ![34, -38, 36, 1],
          ![18, -31, 41, 1], ![14, -14, 48, 2], ![19, -25, 44, 1], ![21, -21, 45, 3],
          ![28, -21, 45, 1], ![35, -31, 40, 1], ![40, -24, 42, 2], ![25, -27, 43, 1],
          ![23, -35, 39, 1], ![24, -36, 38, 2], ![17, -28, 43, 1], ![13, -13, 49, 1],
          ![40, -30, 40, 1], ![24, -37, 38, 1], ![30, -36, 36, 6], ![18, -34, 40, 1],
          ![14, -22, 46, 1], ![32, -40, 32, 8], ![42, -21, 42, 7], ![33, -21, 45, 1],
          ![22, -42, 35, 1], ![45, -30, 39, 3], ![24, -40, 36, 2], ![15, -25, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![82, 0, 0, 41], ![36, -32, 40, 2], ![14, -23, 46, 1], ![24, -22, 46, 1],
          ![24, -33, 41, 1], ![44, -11, 44, 11], ![52, -24, 40, 4], ![18, -18, 48, 1],
          ![18, -18, 45, 9], ![10, -12, 50, 2], ![15, -26, 45, 1], ![18, -26, 45, 1],
          ![22, -30, 43, 1], ![30, -15, 48, 1], ![16, -12, 50, 2], ![36, -21, 45, 3],
          ![39, -35, 39, 1], ![24, -10, 50, 2], ![39, -37, 38, 1], ![47, -43, 33, 1],
          ![8, -11, 51, 1], ![68, -17, 34, 17], ![18, -24, 46, 2], ![22, -38, 39, 1],
          ![28, -36, 40, 1], ![32, -40, 36, 4], ![39, -48, 30, 3], ![12, -18, 49, 1],
          ![28, -38, 39, 1], ![15, -15, 50, 1], ![16, -20, 48, 2], ![14, -12, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -18, 49, 1], ![84, 0, 0, 42], ![15, -26, 46, 1], ![18, -26, 46, 1],
          ![30, -40, 38, 1], ![15, -16, 50, 1], ![20, -28, 44, 4], ![32, -40, 38, 1],
          ![20, -36, 41, 1], ![26, -40, 38, 2], ![34, -43, 36, 1], ![37, -25, 45, 1],
          ![24, -27, 45, 3], ![15, -27, 46, 1], ![20, -34, 42, 2], ![30, -32, 43, 1],
          ![22, -33, 43, 1], ![24, -26, 46, 2], ![23, -16, 50, 1], ![42, -36, 39, 3],
          ![24, -40, 39, 1], ![18, -23, 48, 1], ![30, -2, 52, 2], ![24, -37, 41, 1],
          ![14, -21, 49, 1], ![32, -36, 40, 4], ![19, -28, 46, 1], ![22, -32, 44, 1],
          ![19, -21, 49, 1], ![13, -16, 51, 1], ![48, 12, 48, 6], ![24, -28, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -42, 38, 1], ![16, -12, 52, 2], ![27, -30, 45, 1], ![86, 0, 0, 43],
          ![24, -21, 49, 1], ![30, -21, 48, 3], ![32, -16, 48, 8], ![52, -26, 39, 13],
          ![23, -31, 45, 1], ![22, -36, 42, 2], ![17, -20, 50, 1], ![32, -32, 44, 1],
          ![13, -23, 49, 1], ![27, -33, 44, 1], ![28, -36, 42, 2], ![28, -31, 45, 1],
          ![18, -24, 48, 3], ![40, -34, 42, 2], ![15, -21, 50, 1], ![22, -32, 45, 1],
          ![39, -37, 41, 1], ![35, -30, 45, 1], ![20, -14, 52, 2], ![30, -30, 45, 3],
          ![14, -16, 52, 1], ![16, -24, 48, 4], ![43, -40, 39, 1], ![12, -22, 50, 1],
          ![14, 14, 56, 7], ![18, -31, 46, 1], ![24, -30, 46, 2], ![28, -23, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -43, 39, 1], ![28, -2, 54, 2], ![9, -9, 54, 3], ![18, -25, 49, 1],
          ![20, -37, 43, 1], ![29, -46, 37, 1], ![88, 0, 0, 44], ![22, -42, 40, 1],
          ![10, -15, 53, 1], ![72, -18, 36, 18], ![19, -32, 46, 1], ![18, -34, 45, 1],
          ![15, -21, 51, 1], ![23, -34, 45, 1], ![40, -40, 40, 2], ![23, -41, 41, 1],
          ![24, -36, 44, 1], ![26, -22, 50, 2], ![30, -27, 48, 1], ![28, -34, 45, 1],
          ![24, -33, 45, 3], ![29, -32, 46, 1], ![30, -42, 40, 2], ![28, -38, 43, 1],
          ![28, -28, 48, 1], ![32, -48, 32, 8], ![24, -33, 46, 1], ![30, -33, 45, 3],
          ![25, -35, 45, 1], ![33, -34, 45, 1], ![62, -26, 42, 2], ![24, -45, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -23, 51, 1], ![24, -24, 50, 2], ![29, -42, 41, 1], ![14, 0, 56, 7],
          ![20, -30, 48, 1], ![31, -33, 46, 1], ![48, -12, 48, 12], ![32, -35, 45, 1],
          ![18, -26, 50, 1], ![40, -42, 40, 2], ![19, -21, 52, 1], ![38, -34, 45, 1],
          ![38, -38, 43, 1], ![36, -39, 42, 3], ![20, -34, 46, 2], ![22, -40, 43, 1],
          ![30, -36, 45, 1], ![24, -44, 40, 2], ![27, -40, 43, 1], ![31, -43, 41, 1],
          ![37, -35, 45, 1], ![12, -17, 54, 1], ![28, -30, 48, 2], ![32, -30, 48, 1],
          ![30, -45, 39, 3], ![20, -20, 52, 4], ![27, -48, 38, 1], ![30, -26, 50, 1],
          ![36, -43, 41, 1], ![19, -30, 49, 1], ![40, -22, 50, 2], ![36, -45, 39, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -32, 48, 1], ![26, -42, 42, 2], ![25, -36, 46, 1], ![18, -18, 54, 1],
          ![20, -26, 51, 1], ![37, -48, 38, 1], ![28, -20, 52, 4], ![10, -16, 55, 1],
          ![24, -40, 44, 1], ![36, -30, 48, 2], ![36, -45, 36, 9], ![14, -22, 53, 1],
          ![40, -40, 43, 1], ![20, -37, 46, 1], ![92, 0, 0, 46], ![20, -27, 51, 1],
          ![20, -22, 53, 1], ![36, -48, 36, 6], ![28, -33, 48, 1], ![34, -32, 48, 1],
          ![24, -27, 51, 1], ![33, -48, 39, 1], ![38, -60, 28, 2], ![17, -23, 53, 1],
          ![20, -30, 50, 1], ![12, -12, 56, 4], ![19, -28, 51, 1], ![34, -51, 37, 1],
          ![42, -54, 33, 3], ![25, -30, 50, 1], ![56, -28, 42, 14], ![24, -28, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -40, 45, 1], ![20, -30, 50, 2], ![76, -19, 38, 19], ![21, -9, 57, 3],
          ![24, -26, 52, 1], ![22, -35, 48, 1], ![48, -24, 48, 8], ![40, -42, 43, 1],
          ![32, -32, 49, 1], ![22, -26, 52, 2], ![27, -35, 48, 1], ![34, -38, 46, 1],
          ![15, -25, 53, 1], ![31, -28, 51, 1], ![18, -18, 54, 6], ![23, -41, 45, 1],
          ![25, -41, 45, 1], ![18, -22, 54, 2], ![30, -31, 50, 1], ![94, 0, 0, 47],
          ![32, -33, 49, 1], ![54, -57, 30, 3], ![28, -14, 56, 2], ![14, -18, 56, 1],
          ![13, -21, 55, 1], ![32, -52, 36, 4], ![23, -23, 54, 1], ![18, -21, 55, 1],
          ![34, -26, 52, 1], ![25, -20, 55, 1], ![24, -36, 48, 2], ![20, -31, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![72, -36, 39, 3], ![28, -46, 42, 2], ![24, -37, 48, 1], ![15, -27, 53, 1],
          ![25, -31, 51, 1], ![35, -42, 42, 7], ![56, -8, 52, 4], ![12, -15, 57, 3],
          ![36, -48, 41, 1], ![30, -40, 46, 2], ![19, -25, 54, 1], ![18, -34, 50, 1],
          ![20, -32, 51, 1], ![23, -34, 50, 1], ![38, -46, 42, 2], ![22, -38, 48, 1],
          ![18, -28, 53, 1], ![36, -36, 48, 2], ![21, -24, 54, 3], ![14, -26, 54, 1],
          ![28, -38, 48, 1], ![19, -26, 54, 1], ![30, -50, 40, 2], ![33, -11, 55, 11],
          ![24, -42, 46, 1], ![96, 0, 0, 48], ![19, -31, 52, 1], ![22, -37, 49, 1],
          ![24, -33, 51, 1], ![33, -34, 50, 1], ![24, -20, 56, 2], ![27, -37, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -44, 45, 1], ![40, -32, 50, 2], ![40, -37, 48, 1], ![29, -33, 51, 1],
          ![12, -18, 57, 3], ![35, -42, 46, 1], ![16, -20, 56, 4], ![20, -36, 50, 1],
          ![18, -13, 59, 1], ![34, -56, 36, 2], ![23, -38, 49, 1], ![36, -18, 54, 9],
          ![18, -28, 54, 1], ![27, -38, 49, 1], ![60, -42, 42, 2], ![22, -28, 54, 1],
          ![12, -18, 58, 1], ![20, -32, 52, 2], ![52, -13, 52, 13], ![30, -40, 48, 1],
          ![32, -45, 45, 1], ![30, -55, 38, 1], ![18, -6, 60, 6], ![40, -27, 53, 1],
          ![30, -30, 53, 1], ![40, -44, 44, 4], ![27, -37, 50, 1], ![22, -18, 58, 1],
          ![17, -27, 55, 1], ![33, -39, 48, 3], ![36, -52, 40, 2], ![28, -26, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![98, 0, 0, 49], ![20, -24, 56, 2], ![32, -37, 50, 1], ![20, -32, 53, 1],
          ![12, -20, 58, 1], ![19, -30, 54, 1], ![32, -4, 60, 4], ![43, -21, 55, 1],
          ![30, -45, 45, 3], ![38, -12, 58, 2], ![45, -32, 51, 1], ![28, -40, 49, 1],
          ![24, -42, 48, 1], ![43, -25, 54, 1], ![16, -20, 58, 2], ![36, -45, 45, 3],
          ![18, -33, 53, 1], ![26, -38, 50, 2], ![19, -31, 54, 1], ![25, -37, 51, 1],
          ![32, -47, 45, 1], ![43, -36, 50, 1], ![16, -26, 56, 2], ![24, -41, 49, 1],
          ![29, -37, 51, 1], ![16, 12, 64, 4], ![21, -30, 54, 3], ![29, -41, 49, 1],
          ![28, -26, 56, 1], ![27, -43, 48, 1], ![56, -56, 36, 2], ![38, -36, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 52, 1], ![12, -12, 60, 6], ![13, -20, 59, 1], ![34, -41, 49, 1],
          ![22, -30, 55, 1], ![27, -40, 50, 1], ![16, 16, 64, 8], ![56, 14, 56, 7],
          ![38, -46, 46, 1], ![18, -32, 54, 2], ![34, -31, 54, 1], ![24, -28, 56, 1],
          ![36, -54, 36, 9], ![23, -23, 58, 1], ![24, -40, 50, 2], ![20, -31, 55, 1],
          ![34, -36, 52, 1], ![28, -32, 54, 2], ![23, -41, 50, 1], ![36, -30, 54, 3],
          ![25, -31, 55, 1], ![28, -41, 50, 1], ![16, -18, 60, 2], ![12, -22, 59, 1],
          ![22, -22, 55, 11], ![40, -48, 44, 4], ![18, -19, 60, 1], ![30, -16, 60, 1],
          ![20, -7, 63, 1], ![27, -45, 48, 1], ![24, -30, 54, 6], ![33, -43, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -20, 60, 1], ![24, -24, 58, 2], ![32, -45, 48, 1], ![44, -30, 54, 1],
          ![17, -23, 59, 1], ![39, -48, 45, 3], ![48, -32, 52, 4], ![37, -43, 49, 1],
          ![36, -28, 56, 1], ![20, -30, 56, 2], ![23, -35, 54, 1], ![25, -37, 53, 1],
          ![44, -52, 43, 1], ![40, -41, 50, 1], ![26, -42, 50, 2], ![40, -30, 55, 1],
          ![102, 0, 0, 51], ![16, -26, 58, 2], ![40, -45, 48, 1], ![30, -41, 51, 1],
          ![14, -12, 63, 1], ![19, -27, 58, 1], ![30, -30, 56, 2], ![30, -18, 60, 3],
          ![22, -38, 53, 1], ![16, 0, 64, 8], ![30, -31, 56, 1], ![18, -25, 59, 1],
          ![19, -25, 59, 1], ![19, -16, 62, 1], ![12, -16, 62, 2], ![28, -34, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -45, 49, 1], ![4, 0, 66, 2], ![84, -21, 42, 21], ![32, -38, 53, 1],
          ![28, -44, 50, 1], ![23, -28, 58, 1], ![44, -72, 24, 4], ![39, -37, 53, 1],
          ![24, -46, 49, 1], ![42, -12, 60, 6], ![24, -41, 52, 1], ![27, -35, 55, 1],
          ![12, -15, 63, 1], ![31, -18, 61, 1], ![24, -44, 50, 2], ![20, -21, 61, 1],
          ![30, -35, 55, 1], ![48, -32, 54, 2], ![32, -37, 54, 1], ![31, -43, 51, 1],
          ![24, -30, 57, 3], ![23, -38, 54, 1], ![14, -24, 60, 2], ![32, -28, 58, 1],
          ![34, -43, 51, 1], ![104, 0, 0, 52], ![17, -30, 58, 1], ![33, -9, 63, 3],
          ![36, -43, 51, 1], ![35, -45, 50, 1], ![24, -24, 60, 2], ![18, -28, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -40, 53, 1], ![44, -50, 46, 2], ![33, -38, 54, 1], ![22, -37, 55, 1],
          ![44, -42, 51, 1], ![43, -51, 46, 1], ![36, -12, 60, 12], ![27, -37, 55, 1],
          ![44, -46, 49, 1], ![56, -14, 56, 14], ![33, -46, 50, 1], ![28, -48, 49, 1],
          ![28, -28, 59, 1], ![54, -27, 54, 9], ![28, -30, 58, 2], ![32, -37, 55, 1],
          ![30, -15, 63, 1], ![16, -6, 66, 2], ![44, -41, 52, 1], ![38, -46, 50, 1],
          ![24, -40, 54, 1], ![19, -32, 58, 1], ![34, -24, 60, 2], ![28, -40, 54, 1],
          ![51, -51, 45, 3], ![24, -12, 64, 4], ![29, -42, 53, 1], ![30, -42, 53, 1],
          ![50, -42, 51, 1], ![27, -27, 60, 1], ![24, -36, 56, 2], ![27, -33, 57, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -55, 45, 1], ![20, -22, 62, 2], ![24, -37, 56, 1], ![106, 0, 0, 53],
          ![28, -30, 59, 1], ![23, -33, 58, 1], ![64, -32, 48, 16], ![22, -20, 63, 1],
          ![27, -43, 53, 1], ![30, -44, 52, 2], ![24, -27, 60, 3], ![42, -37, 55, 1],
          ![34, -32, 58, 1], ![25, -26, 61, 1], ![84, -24, 48, 2], ![33, -43, 53, 1],
          ![15, -27, 61, 1], ![18, -6, 66, 6], ![25, -40, 55, 1], ![22, -42, 54, 1],
          ![14, -22, 63, 1], ![27, -42, 54, 1], ![18, -24, 62, 2], ![30, -40, 55, 1],
          ![34, -47, 51, 1], ![40, -24, 60, 4], ![43, -40, 54, 1], ![32, -42, 54, 1],
          ![15, -21, 63, 3], ![47, -47, 50, 1], ![24, -34, 58, 2], ![34, -38, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -61, 41, 1], ![28, -42, 54, 2], ![40, -37, 56, 1], ![42, -33, 57, 3],
          ![42, -56, 42, 7], ![18, -31, 60, 1], ![28, -28, 60, 4], ![30, -30, 60, 1],
          ![25, -45, 53, 1], ![88, -22, 44, 22], ![30, -35, 58, 1], ![30, -45, 53, 1],
          ![36, -48, 51, 1], ![19, -21, 64, 1], ![108, 0, 0, 54], ![35, -41, 55, 1],
          ![27, -23, 63, 1], ![22, -26, 62, 2], ![39, -48, 51, 1], ![42, -42, 54, 1],
          ![12, -22, 64, 1], ![45, -51, 48, 3], ![38, -46, 52, 2], ![15, -25, 63, 1],
          ![17, -25, 63, 1], ![40, -48, 48, 8], ![59, -41, 52, 1], ![34, -63, 41, 1],
          ![40, -41, 55, 1], ![20, -37, 58, 1], ![20, -32, 60, 2], ![44, -48, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -24, 63, 3], ![16, -16, 66, 2], ![28, -41, 56, 1], ![42, -45, 53, 1],
          ![40, -27, 61, 1], ![24, -45, 54, 1], ![60, -40, 52, 4], ![36, -30, 60, 3],
          ![23, -31, 61, 1], ![30, -32, 60, 2], ![38, -31, 60, 1], ![21, -21, 63, 7],
          ![29, -47, 53, 1], ![19, -36, 59, 1], ![36, -36, 58, 2], ![18, -34, 60, 1],
          ![15, -27, 63, 1], ![48, -42, 54, 2], ![45, -18, 63, 3], ![20, -32, 61, 1],
          ![28, -44, 55, 1], ![29, -36, 59, 1], ![54, -24, 60, 2], ![28, -34, 60, 1],
          ![32, -38, 58, 1], ![24, -24, 60, 12], ![33, -44, 55, 1], ![39, -47, 53, 1],
          ![33, -51, 51, 1], ![17, -28, 63, 1], ![56, -30, 58, 2], ![34, -36, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -48, 53, 1], ![36, -52, 50, 2], ![23, -28, 63, 1], ![25, -45, 55, 1],
          ![36, -39, 57, 3], ![19, -31, 62, 1], ![48, -28, 60, 4], ![40, -51, 51, 1],
          ![14, -10, 69, 1], ![14, -20, 66, 2], ![34, -43, 56, 1], ![39, -39, 57, 3],
          ![22, -40, 58, 1], ![25, -40, 58, 1], ![20, -20, 66, 2], ![31, -33, 61, 1],
          ![53, -41, 55, 1], ![54, -50, 50, 2], ![43, -44, 55, 1], ![28, -36, 60, 1],
          ![32, -28, 63, 1], ![22, -27, 64, 1], ![42, -30, 60, 6], ![30, -46, 55, 1],
          ![33, -61, 45, 1], ![52, -64, 40, 4], ![27, -48, 54, 1], ![20, -22, 66, 1],
          ![20, -25, 65, 1], ![45, -45, 54, 3], ![20, -32, 62, 2], ![31, -53, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, -27, 63, 1], ![44, -56, 48, 2], ![14, -23, 66, 1], ![32, -50, 53, 1],
          ![38, -46, 55, 1], ![15, -26, 65, 1], ![112, 0, 0, 56], ![38, -48, 54, 1],
          ![54, -18, 63, 3], ![30, -32, 62, 2], ![44, -55, 44, 11], ![28, -28, 64, 1],
          ![24, -40, 59, 1], ![25, -42, 58, 1], ![10, -10, 70, 2], ![18, 18, 72, 9],
          ![40, -50, 53, 1], ![40, -44, 56, 2], ![49, -52, 51, 1], ![28, -36, 61, 1],
          ![20, -32, 63, 1], ![92, -23, 46, 23], ![30, -52, 52, 2], ![68, -34, 51, 17],
          ![34, -42, 58, 1], ![32, -36, 60, 4], ![51, -60, 45, 3], ![50, -45, 55, 1],
          ![20, -37, 61, 1], ![23, -43, 58, 1], ![36, -68, 40, 2], ![28, -13, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![29, -41, 59, 1], ![36, -18, 66, 6], ![33, -50, 54, 1], ![22, -33, 63, 1],
          ![39, -13, 65, 13], ![39, -40, 59, 1], ![56, -48, 52, 4], ![40, -46, 56, 1],
          ![34, -41, 59, 1], ![36, -46, 56, 2], ![55, -52, 51, 1], ![22, -40, 60, 1],
          ![21, -15, 69, 3], ![21, -7, 70, 7], ![16, -20, 68, 2], ![24, -36, 62, 1],
          ![40, -36, 61, 1], ![16, -26, 66, 2], ![29, -38, 61, 1], ![114, 0, 0, 57],
          ![32, -42, 59, 1], ![29, -36, 62, 1], ![12, -6, 72, 2], ![72, -57, 45, 1],
          ![44, -50, 54, 1], ![64, 16, 64, 8], ![17, -30, 65, 1], ![20, -30, 65, 1],
          ![52, -57, 49, 1], ![39, -51, 54, 1], ![120, -60, 18, 6], ![20, -35, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -35, 63, 1], ![28, -20, 68, 2], ![19, -28, 66, 1], ![38, -33, 63, 1],
          ![32, -43, 59, 1], ![51, -66, 42, 3], ![40, -28, 64, 4], ![24, -28, 66, 1],
          ![18, -31, 65, 1], ![46, -38, 60, 2], ![27, -33, 64, 1], ![23, -31, 65, 1],
          ![22, -42, 60, 1], ![39, -36, 62, 1], ![34, -26, 66, 2], ![28, -51, 55, 1],
          ![18, 0, 72, 9], ![28, -52, 54, 2], ![34, -27, 66, 1], ![44, -48, 56, 1],
          ![32, -42, 60, 1], ![40, -45, 58, 1], ![28, -22, 68, 2], ![39, -33, 63, 3],
          ![22, -32, 65, 1], ![24, -32, 64, 4], ![33, -18, 69, 1], ![42, -43, 59, 1],
          ![23, -41, 61, 1], ![37, -30, 65, 1], ![26, -46, 58, 2], ![24, -45, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -37, 63, 1], ![116, 0, 0, 58], ![45, -51, 54, 3], ![35, -55, 53, 1],
          ![32, -52, 55, 1], ![30, -47, 58, 1], ![40, -40, 60, 4], ![47, -33, 63, 1],
          ![14, -14, 70, 7], ![24, -6, 72, 6], ![18, -31, 66, 1], ![18, -23, 69, 1],
          ![42, -42, 60, 1], ![25, -42, 61, 1], ![26, -18, 70, 2], ![20, -20, 70, 1],
          ![28, -44, 60, 1], ![48, -52, 54, 2], ![57, -72, 39, 1], ![18, -34, 65, 1],
          ![27, -21, 69, 3], ![27, -48, 58, 1], ![16, -26, 68, 2], ![40, -41, 61, 1],
          ![34, -42, 61, 1], ![12, -12, 72, 4], ![33, -48, 58, 1], ![30, -21, 69, 3],
          ![24, -32, 66, 1], ![24, -41, 62, 1], ![34, -30, 66, 2], ![40, -37, 63, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![38, -44, 60, 1], ![46, -46, 58, 2], ![39, -35, 64, 1], ![27, -47, 59, 1],
          ![19, -25, 69, 1], ![32, -45, 60, 1], ![96, -24, 48, 24], ![32, -47, 59, 1],
          ![27, -35, 65, 1], ![54, -40, 60, 2], ![24, -33, 66, 1], ![58, -60, 49, 1],
          ![36, -43, 61, 1], ![21, -24, 69, 3], ![20, -22, 70, 2], ![28, -35, 63, 7],
          ![118, 0, 0, 59], ![40, -30, 66, 2], ![29, -56, 54, 1], ![39, -43, 61, 1],
          ![30, -46, 60, 1], ![27, -48, 59, 1], ![50, -60, 50, 2], ![32, -40, 63, 1],
          ![27, -39, 63, 3], ![32, -44, 60, 4], ![27, -50, 58, 1], ![44, -22, 66, 11],
          ![17, -27, 69, 1], ![35, -40, 63, 1], ![30, -42, 62, 2], ![33, -39, 63, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -55, 55, 1], ![20, -34, 66, 2], ![37, -40, 63, 1], ![38, -61, 51, 1],
          ![22, -30, 68, 1], ![15, -25, 70, 1], ![40, -44, 60, 4], ![40, -55, 55, 1],
          ![27, -27, 69, 1], ![46, -2, 72, 2], ![51, -54, 54, 3], ![26, -26, 65, 13],
          ![42, -48, 59, 1], ![55, -47, 58, 1], ![36, -50, 58, 2], ![24, -42, 63, 1],
          ![24, -40, 64, 1], ![72, -36, 54, 18], ![25, -46, 61, 1], ![28, -46, 61, 1],
          ![20, -36, 66, 1], ![23, -36, 66, 1], ![30, -54, 56, 2], ![38, -56, 55, 1],
          ![47, -55, 55, 1], ![64, -16, 64, 16], ![62, -63, 48, 1], ![32, -58, 54, 1],
          ![60, -33, 63, 3], ![47, -50, 58, 1], ![28, -44, 62, 2], ![34, -50, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -43, 63, 1], ![24, -36, 66, 2], ![39, -61, 52, 1], ![51, -75, 39, 3],
          ![25, -47, 61, 1], ![24, -37, 66, 1], ![48, -52, 56, 4], ![32, -43, 63, 1],
          ![50, -50, 58, 1], ![18, -32, 68, 2], ![49, -14, 70, 7], ![34, -47, 61, 1],
          ![36, -63, 51, 1], ![9, -16, 74, 1], ![72, -48, 54, 6], ![40, -30, 68, 1],
          ![30, -56, 56, 1], ![28, -32, 68, 2], ![29, -30, 69, 1], ![24, -46, 62, 1],
          ![44, -50, 59, 1], ![21, -21, 72, 3], ![38, -52, 58, 2], ![24, -31, 69, 1],
          ![30, -40, 65, 1], ![40, -60, 52, 4], ![29, -38, 66, 1], ![34, -46, 62, 1],
          ![30, -50, 60, 1], ![31, -38, 66, 1], ![40, -74, 42, 2], ![29, -31, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![60, -36, 63, 3], ![28, -46, 62, 2], ![23, -43, 64, 1], ![25, -45, 63, 1],
          ![27, -45, 63, 1], ![39, -46, 62, 1], ![48, -60, 52, 4], ![36, -54, 57, 3],
          ![30, -41, 65, 1], ![30, -50, 60, 2], ![39, -60, 54, 1], ![22, -30, 70, 1],
          ![25, -27, 71, 1], ![40, -57, 56, 1], ![38, -46, 62, 2], ![42, -50, 60, 1],
          ![122, 0, 0, 61], ![42, -14, 70, 14], ![45, -54, 54, 9], ![22, -42, 65, 1],
          ![28, -53, 59, 1], ![27, -42, 65, 1], ![40, -50, 60, 2], ![27, -33, 69, 1],
          ![38, -41, 65, 1], ![48, -60, 48, 12], ![23, -31, 70, 1], ![32, -42, 65, 1],
          ![44, -66, 44, 11], ![56, -33, 66, 1], ![66, -62, 50, 2], ![44, -23, 71, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block047Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![22, -23, 73, 1], ![24, -40, 66, 2], ![23, -16, 75, 1], ![32, -52, 60, 1],
          ![36, -60, 54, 3], ![24, -45, 64, 1], ![48, -64, 48, 8], ![25, -47, 63, 1],
          ![45, -45, 63, 1], ![26, -36, 68, 2], ![20, -37, 68, 1], ![54, -48, 60, 3],
          ![28, -23, 73, 1], ![27, -32, 70, 1], ![6, -6, 78, 2], ![28, -51, 61, 1],
          ![30, -51, 61, 1], ![20, -32, 70, 2], ![35, -31, 70, 1], ![42, -52, 60, 1],
          ![36, -28, 71, 1], ![49, -72, 46, 1], ![78, -36, 60, 6], ![24, -46, 64, 1],
          ![28, -44, 65, 1], ![56, -72, 44, 4], ![27, -48, 63, 1], ![30, -42, 66, 1],
          ![29, -55, 59, 1], ![15, -18, 75, 3], ![18, -22, 74, 2], ![28, -38, 68, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block047_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 47
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block048Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -36, 69, 1], ![124, 0, 0, 62], ![17, -20, 75, 1], ![18, -34, 70, 1],
          ![43, -61, 55, 1], ![23, -34, 70, 1], ![28, -12, 76, 4], ![38, -48, 63, 1],
          ![24, -18, 75, 3], ![46, -52, 60, 2], ![27, -47, 64, 1], ![30, -45, 65, 1],
          ![21, -7, 77, 7], ![31, -43, 66, 1], ![44, -56, 58, 2], ![36, -15, 75, 3],
          ![40, -52, 61, 1], ![24, -34, 70, 2], ![34, -43, 66, 1], ![52, -52, 60, 1],
          ![38, -38, 68, 1], ![34, -51, 62, 1], ![50, -52, 60, 2], ![31, -53, 61, 1],
          ![50, -67, 51, 1], ![24, -24, 72, 8], ![27, -36, 69, 3], ![22, -40, 68, 1],
          ![24, -33, 71, 1], ![30, -55, 60, 1], ![44, -60, 56, 2], ![22, -22, 75, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block048_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 48
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block049Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -48, 64, 1], ![48, -60, 54, 6], ![27, -38, 69, 1], ![28, -38, 69, 1],
          ![48, -48, 63, 1], ![25, -36, 70, 1], ![72, -76, 40, 4], ![31, -33, 71, 1],
          ![28, -28, 73, 1], ![26, -40, 68, 2], ![74, -67, 48, 1], ![34, -27, 73, 1],
          ![24, -30, 72, 3], ![47, -32, 70, 1], ![56, -52, 60, 2], ![40, -50, 63, 1],
          ![44, -36, 69, 1], ![58, -62, 54, 2], ![33, -36, 70, 1], ![126, 0, 0, 63],
          ![76, -38, 57, 19], ![37, -38, 69, 1], ![38, -44, 66, 2], ![32, -22, 75, 1],
          ![20, -30, 73, 1], ![96, -48, 52, 4], ![43, -65, 54, 1], ![40, -56, 60, 1],
          ![45, -31, 71, 1], ![25, -46, 66, 1], ![30, -42, 66, 6], ![38, -58, 59, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block049_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 49
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block050Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -40, 69, 1], ![44, -34, 70, 2], ![50, -55, 60, 1], ![28, -40, 69, 1],
          ![32, -60, 58, 1], ![39, -60, 57, 3], ![16, -20, 76, 4], ![20, -36, 71, 1],
          ![48, -46, 65, 1], ![54, -54, 60, 2], ![25, -36, 71, 1], ![32, -30, 73, 1],
          ![18, -26, 75, 1], ![19, -23, 76, 1], ![56, -36, 68, 2], ![65, -67, 51, 1],
          ![30, -51, 63, 3], ![26, -38, 70, 2], ![68, -17, 68, 17], ![30, -56, 61, 1],
          ![40, -52, 63, 1], ![55, -55, 60, 1], ![104, -26, 52, 26], ![36, -39, 69, 3],
          ![24, -32, 73, 1], ![28, -32, 72, 4], ![34, -51, 64, 1], ![12, -18, 78, 1],
          ![32, -53, 63, 1], ![19, -30, 74, 1], ![48, -40, 68, 2], ![30, -26, 75, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block050_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 50
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block051Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -37, 71, 1], ![38, -54, 62, 2], ![45, -3, 78, 3], ![18, -33, 73, 1],
          ![22, -40, 70, 1], ![27, -50, 65, 1], ![128, 0, 0, 64], ![52, -60, 58, 1],
          ![32, -50, 65, 1], ![48, -54, 60, 6], ![39, -60, 59, 1], ![32, -52, 64, 1],
          ![36, -48, 66, 1], ![66, -33, 66, 11], ![28, -28, 70, 14], ![39, -57, 61, 1],
          ![34, -62, 58, 1], ![24, -40, 70, 2], ![39, -48, 66, 1], ![23, -43, 69, 1],
          ![72, 18, 72, 9], ![23, -41, 70, 1], ![30, -40, 70, 2], ![34, -56, 62, 1],
          ![60, -82, 41, 1], ![16, -24, 76, 4], ![17, -32, 74, 1], ![24, -18, 78, 3],
          ![33, -51, 65, 1], ![28, -53, 64, 1], ![28, -36, 72, 2], ![44, -48, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block051_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 51
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block052Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -58, 61, 1], ![38, -62, 58, 2], ![27, -32, 74, 1], ![30, -55, 63, 1],
          ![32, -55, 63, 1], ![55, -52, 63, 1], ![48, -24, 72, 12], ![40, -51, 65, 1],
          ![27, -35, 73, 1], ![38, -56, 62, 2], ![55, -46, 66, 1], ![45, -37, 71, 1],
          ![32, -32, 74, 1], ![33, -54, 63, 3], ![28, -32, 74, 2], ![54, -60, 59, 1],
          ![42, -60, 60, 1], ![48, -62, 58, 2], ![28, -33, 74, 1], ![24, -28, 76, 1],
          ![45, -51, 65, 1], ![49, -35, 70, 7], ![34, -60, 60, 2], ![24, -45, 69, 1],
          ![42, -54, 63, 3], ![24, -8, 80, 8], ![30, -47, 68, 1], ![25, -41, 71, 1],
          ![28, -31, 75, 1], ![30, -51, 66, 1], ![48, -56, 62, 2], ![60, -51, 63, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block052_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 52
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block053Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -41, 71, 1], ![36, -42, 70, 2], ![35, -51, 66, 1], ![47, -43, 69, 1],
          ![24, -37, 73, 1], ![23, -20, 79, 1], ![44, -52, 64, 4], ![33, -63, 59, 1],
          ![38, -45, 69, 1], ![66, -32, 70, 2], ![30, -21, 78, 3], ![28, -48, 68, 1],
          ![24, -42, 71, 1], ![38, -55, 64, 1], ![44, -50, 66, 2], ![35, -57, 63, 1],
          ![38, -41, 71, 1], ![24, -36, 72, 6], ![33, -44, 70, 1], ![22, -38, 73, 1],
          ![34, -52, 66, 1], ![35, -52, 66, 1], ![20, -30, 76, 2], ![34, -42, 71, 1],
          ![28, -38, 73, 1], ![40, -60, 60, 4], ![18, -19, 80, 1], ![55, -55, 63, 1],
          ![36, -45, 69, 3], ![27, -45, 70, 1], ![46, -42, 70, 2], ![18, -34, 75, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block053_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 53
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block054Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![45, -57, 63, 1], ![50, -50, 66, 2], ![32, -45, 70, 1], ![42, -3, 81, 3],
          ![40, -61, 61, 1], ![31, -53, 66, 1], ![48, -60, 60, 4], ![38, -58, 63, 1],
          ![34, -43, 71, 1], ![46, -26, 76, 2], ![36, -53, 66, 1], ![24, -32, 76, 1],
          ![36, -43, 71, 1], ![27, -37, 74, 1], ![132, 0, 0, 66], ![20, -35, 75, 1],
          ![42, -21, 77, 7], ![24, -26, 78, 2], ![40, -45, 70, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block054_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code 54
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Witnesses :
    Fin 55 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block046Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block047Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block048Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block049Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block050Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block051Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block052Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block053Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block054Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081_checked :
    ∀ b : Fin 55,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block046_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block047_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block048_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block049_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block050_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block051_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block052_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block053_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Block054_checked

/-- The checked finite certificate for representative 081. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative081_checked

/-- Escalation code for representative 082. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 3, 9)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 082. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 0, 1], ![4, 0, 0, 2], ![4, 1, 2, 1], ![6, 0, 0, 3], ![3, -2, 3, 1],
          ![3, -1, 4, 1], ![8, 0, 0, 4], ![6, -2, 4, 1], ![5, 0, 5, 1], ![8, 2, 4, 2],
          ![4, -6, 3, 1], ![3, -4, 5, 1], ![1, 2, 7, 1], ![5, -5, 5, 1], ![12, 0, 0, 6],
          ![5, -6, 5, 1], ![9, -8, 3, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 082. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Block000_checked

/-- The checked finite certificate for representative 082. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative082_checked

/-- Escalation code for representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 3, 10)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 0, 1], ![4, 0, 0, 2], ![3, -1, 2, 1], ![6, 0, 0, 3], ![7, -3, 1, 1],
          ![5, -4, 2, 1], ![8, 0, 0, 4], ![2, 0, 5, 1], ![3, -1, 5, 1], ![6, -2, 4, 2],
          ![1, 0, 6, 1], ![8, -1, 5, 1], ![6, 0, 6, 1], ![3, -3, 6, 1], ![12, 0, 0, 6],
          ![5, -1, 7, 1], ![10, -10, -1, 1], ![14, -6, 2, 2], ![11, -9, 2, 1],
          ![14, 0, 0, 7], ![10, -1, 7, 1], ![9, -3, 6, 3], ![10, -8, 4, 2], ![6, 1, 9, 1],
          ![8, -6, 7, 1], ![16, 0, 0, 8], ![3, 1, 10, 1], ![16, -8, 4, 1], ![6, -4, 9, 1],
          ![11, -5, 8, 1], ![4, 0, 10, 2], ![6, -9, 7, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, 0, 0, 9], ![6, -2, 10, 2], ![7, -11, 6, 1], ![7, -1, 11, 1], ![3, -3, 11, 1],
          ![5, -6, 10, 1], ![12, -4, 8, 4], ![21, -9, 3, 3], ![8, -4, 11, 1],
          ![2, 0, 12, 2], ![3, -3, 12, 1], ![6, -6, 11, 1], ![14, -8, 9, 1],
          ![15, -5, 10, 1], ![16, -2, 10, 2], ![12, -10, 9, 1], ![22, 0, 0, 11],
          ![12, 0, 12, 2], ![15, -12, 6, 3], ![10, -10, 10, 1], ![10, -6, 12, 1],
          ![7, 0, 14, 1], ![6, -6, 12, 2], ![2, 3, 15, 1], ![6, -10, 11, 1],
          ![24, 0, 0, 12], ![7, -12, 10, 1], ![12, -8, 12, 1], ![7, -11, 11, 1],
          ![7, -5, 14, 1], ![10, -2, 14, 2], ![2, 2, 16, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -10, 11, 1], ![20, -20, -2, 2], ![12, -5, 14, 1], ![26, 0, 0, 13],
          ![6, 0, 15, 3], ![13, -14, 10, 1], ![28, -12, 4, 4], ![13, -13, 11, 1],
          ![8, -6, 15, 1], ![22, -18, 4, 2], ![11, -1, 16, 1], ![9, -3, 15, 3],
          ![14, -8, 14, 1], ![7, -10, 14, 1], ![28, 0, 0, 14], ![6, -6, 16, 1],
          ![12, -10, 14, 1], ![20, -2, 14, 2], ![5, -4, 17, 1], ![16, -15, 11, 1],
          ![12, -6, 16, 1], ![7, -10, 15, 1], ![18, -6, 12, 6], ![20, -16, 10, 1],
          ![12, -10, 15, 1], ![20, -16, 8, 4], ![8, -9, 16, 1], ![10, -16, 12, 1],
          ![20, -14, 12, 1], ![3, 0, 18, 3], ![12, 2, 18, 2], ![8, -8, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -14, 14, 1], ![16, -12, 14, 2], ![7, -11, 16, 1], ![18, -8, 16, 1],
          ![10, -9, 17, 1], ![10, -15, 14, 1], ![32, 0, 0, 16], ![5, -5, 19, 1],
          ![24, -3, 15, 3], ![6, 2, 20, 2], ![13, -14, 15, 1], ![8, -11, 17, 1],
          ![10, -11, 17, 1], ![12, -13, 16, 1], ![32, -16, 8, 2], ![18, 0, 18, 3],
          ![6, -10, 18, 1], ![12, -8, 18, 2], ![11, -10, 18, 1], ![34, 0, 0, 17],
          ![14, -23, 9, 1], ![21, -7, 14, 7], ![22, -10, 16, 2], ![10, -9, 19, 1],
          ![11, -9, 19, 1], ![8, 0, 20, 4], ![9, -9, 18, 3], ![10, -10, 19, 1],
          ![6, -5, 21, 1], ![11, -19, 14, 1], ![12, -18, 14, 2], ![6, -6, 21, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -16, 16, 1], ![36, 0, 0, 18], ![7, -3, 22, 1], ![17, -23, 11, 1],
          ![12, -20, 14, 1], ![15, -20, 14, 1], ![12, -4, 20, 4], ![8, -8, 21, 1],
          ![16, -5, 21, 1], ![14, -22, 12, 2], ![11, -15, 18, 1], ![8, -9, 21, 1],
          ![15, -3, 21, 3], ![20, -25, 10, 1], ![14, -2, 22, 2], ![6, -10, 21, 1],
          ![38, 0, 0, 19], ![6, -6, 22, 2], ![7, -8, 22, 1], ![30, -30, -3, 3],
          ![7, -11, 21, 1], ![23, -16, 17, 1], ![10, -12, 20, 2], ![15, -15, 19, 1],
          ![16, -20, 16, 1], ![24, -8, 16, 8], ![14, -23, 14, 1], ![16, -19, 17, 1],
          ![2, 0, 25, 1], ![12, -21, 16, 1], ![42, -18, 6, 6], ![18, -8, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -13, 21, 1], ![16, -8, 22, 2], ![15, -15, 20, 1], ![22, -22, 15, 1],
          ![8, -14, 21, 1], ![33, -27, 6, 3], ![4, 0, 24, 4], ![13, -21, 17, 1],
          ![14, -18, 19, 1], ![6, -6, 24, 2], ![8, -13, 22, 1], ![18, -16, 20, 1],
          ![16, -20, 18, 1], ![19, -18, 19, 1], ![12, -12, 22, 2], ![15, -19, 19, 1],
          ![42, 0, 0, 21], ![28, -16, 18, 2], ![21, -20, 18, 1], ![16, -8, 24, 1],
          ![10, -10, 24, 1], ![17, -16, 21, 1], ![30, -10, 20, 2], ![30, -3, 21, 3],
          ![17, -23, 17, 1], ![32, -4, 20, 4], ![27, -15, 20, 1], ![8, -9, 25, 1],
          ![10, -16, 22, 1], ![13, -16, 22, 1], ![24, -20, 18, 2], ![13, -9, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -20, 20, 1], ![44, 0, 0, 22], ![27, -9, 18, 9], ![23, -1, 25, 1],
          ![8, -8, 26, 1], ![23, -19, 20, 1], ![24, 0, 24, 4], ![12, -8, 26, 1],
          ![13, -11, 25, 1], ![30, -24, 12, 6], ![7, -12, 25, 1], ![10, -6, 27, 1],
          ![12, -12, 25, 1], ![17, -18, 22, 1], ![20, -20, 20, 2], ![12, -22, 20, 1],
          ![5, 1, 29, 1], ![20, -12, 24, 2], ![7, -11, 26, 1], ![46, 0, 0, 23],
          ![18, 3, 27, 3], ![31, -25, 16, 1], ![14, 0, 28, 2], ![49, -21, 7, 7],
          ![11, -9, 27, 1], ![12, -12, 24, 4], ![31, -14, 22, 1], ![24, -18, 21, 3],
          ![10, -15, 25, 1], ![8, -13, 26, 1], ![4, 6, 30, 2], ![15, -15, 25, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -11, 27, 1], ![12, -20, 22, 2], ![17, -28, 17, 1], ![8, -14, 26, 1],
          ![14, -18, 24, 1], ![13, -14, 26, 1], ![48, 0, 0, 24], ![25, -25, 19, 1],
          ![22, -8, 27, 1], ![14, -24, 20, 2], ![11, -19, 24, 1], ![8, -13, 27, 1],
          ![20, -16, 25, 1], ![9, 3, 30, 3], ![24, -16, 24, 2], ![17, -5, 29, 1],
          ![6, 0, 31, 1], ![14, -22, 22, 2], ![11, -14, 27, 1], ![7, -1, 31, 1],
          ![16, -16, 26, 1], ![15, -14, 27, 1], ![14, -10, 28, 2], ![16, -8, 29, 1],
          ![48, -24, 12, 3], ![20, -4, 28, 4], ![13, -6, 30, 1], ![22, -20, 24, 1],
          ![18, -19, 25, 1], ![21, -24, 22, 1], ![4, 4, 32, 2], ![18, -12, 27, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -30, 18, 1], ![32, -20, 22, 2], ![17, -20, 25, 1], ![18, -18, 26, 1],
          ![23, -19, 25, 1], ![20, -5, 30, 1], ![40, -40, -4, 4], ![13, -21, 25, 1],
          ![15, -21, 25, 1], ![24, -10, 28, 2], ![33, -15, 24, 3], ![18, -26, 22, 1],
          ![14, -13, 29, 1], ![11, -20, 26, 1], ![52, 0, 0, 26], ![12, -22, 25, 1],
          ![12, -8, 31, 1], ![12, 0, 30, 6], ![35, -28, 14, 7], ![16, -24, 24, 1],
          ![11, -19, 27, 1], ![12, -21, 26, 1], ![26, -28, 20, 2], ![22, -22, 25, 1],
          ![22, -18, 27, 1], ![56, -24, 8, 8], ![17, -12, 30, 1], ![17, -15, 29, 1],
          ![18, -27, 21, 3], ![17, -28, 22, 1], ![26, -26, 22, 2], ![26, -20, 26, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -15, 29, 1], ![16, -12, 30, 2], ![33, -11, 22, 11], ![54, 0, 0, 27],
          ![13, -21, 27, 1], ![10, -15, 30, 1], ![44, -36, 8, 4], ![18, -21, 27, 1],
          ![8, -13, 31, 1], ![22, -2, 32, 2], ![16, -9, 32, 1], ![25, -15, 29, 1],
          ![10, -16, 30, 1], ![13, -16, 30, 1], ![18, -6, 30, 6], ![22, -25, 25, 1],
          ![21, -31, 21, 1], ![28, -16, 28, 2], ![15, -11, 32, 1], ![22, -8, 32, 1],
          ![15, -19, 29, 1], ![21, -33, 18, 3], ![14, -20, 28, 2], ![18, -23, 27, 1],
          ![16, -28, 24, 1], ![56, 0, 0, 28], ![12, -13, 32, 1], ![21, -19, 29, 1],
          ![22, -23, 27, 1], ![17, -20, 29, 1], ![12, -12, 32, 2], ![10, -14, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -3, 33, 3], ![24, -20, 28, 2], ![17, -26, 26, 1], ![25, -19, 29, 1],
          ![16, -14, 32, 1], ![21, -26, 26, 1], ![40, -4, 28, 4], ![9, -9, 33, 3],
          ![28, -23, 27, 1], ![10, -8, 34, 2], ![25, -20, 29, 1], ![12, -18, 31, 1],
          ![30, -35, 19, 1], ![17, -20, 30, 1], ![32, -30, 22, 2], ![22, -30, 24, 1],
          ![58, 0, 0, 29], ![24, -12, 32, 2], ![15, -18, 30, 3], ![13, -19, 31, 1],
          ![14, -23, 29, 1], ![17, -28, 26, 1], ![14, -20, 30, 2], ![11, -15, 33, 1],
          ![20, -10, 34, 1], ![36, -12, 24, 12], ![7, -10, 35, 1], ![12, -22, 30, 1],
          ![12, -18, 32, 1], ![15, -24, 29, 1], ![40, -32, 20, 2], ![23, -19, 31, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -11, 35, 1], ![24, -20, 30, 2], ![11, -14, 34, 1], ![12, -21, 31, 1],
          ![63, -27, 9, 9], ![15, -19, 32, 1], ![40, -32, 16, 8], ![17, -25, 29, 1],
          ![12, -12, 35, 1], ![16, -18, 32, 2], ![31, -34, 22, 1], ![24, -12, 33, 3],
          ![22, -25, 29, 1], ![13, -24, 30, 1], ![20, -32, 24, 2], ![18, -24, 30, 1],
          ![20, -29, 27, 1], ![40, -28, 24, 2], ![7, -11, 36, 1], ![8, -14, 35, 1],
          ![14, 0, 35, 7], ![15, -21, 32, 1], ![6, 0, 36, 6], ![18, -23, 31, 1],
          ![22, -12, 35, 1], ![24, 4, 36, 4], ![20, -25, 30, 1], ![12, -15, 35, 1],
          ![22, -23, 31, 1], ![9, -9, 36, 3], ![16, -16, 34, 2], ![16, -20, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![62, 0, 0, 31], ![20, -28, 28, 2], ![30, -19, 32, 1], ![20, -26, 30, 1],
          ![16, -28, 29, 1], ![19, -28, 29, 1], ![32, -24, 28, 4], ![23, -31, 27, 1],
          ![18, -18, 33, 3], ![14, -22, 32, 2], ![25, -26, 30, 1], ![20, -16, 35, 1],
          ![21, -25, 31, 1], ![11, -15, 36, 1], ![36, -16, 32, 2], ![42, -24, 27, 3],
          ![16, -24, 32, 1], ![20, -18, 34, 2], ![17, -26, 31, 1], ![20, -24, 32, 1],
          ![13, -13, 37, 1], ![39, -13, 26, 13], ![20, -30, 28, 2], ![26, -29, 29, 1],
          ![16, -16, 36, 1], ![64, 0, 0, 32], ![45, -15, 30, 3], ![21, -7, 35, 7],
          ![22, -30, 29, 1], ![33, -26, 30, 1], ![10, -10, 38, 2], ![6, -9, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, -25, 31, 1], ![48, -6, 30, 6], ![25, -36, 25, 1], ![28, -33, 27, 1],
          ![12, -18, 36, 1], ![7, -10, 39, 1], ![12, 4, 40, 4], ![10, -16, 37, 1],
          ![20, -20, 35, 1], ![26, -28, 30, 2], ![14, -23, 34, 1], ![16, -25, 33, 1],
          ![36, -30, 27, 3], ![19, -23, 34, 1], ![16, -22, 34, 2], ![21, -25, 33, 1],
          ![20, -21, 35, 1], ![20, -22, 34, 2], ![39, -28, 29, 1], ![66, 0, 0, 33],
          ![16, -24, 34, 1], ![17, -22, 35, 1], ![24, -26, 32, 2], ![12, -18, 37, 1],
          ![18, -28, 32, 1], ![64, -32, 16, 4], ![31, -36, 26, 1], ![16, -30, 31, 1],
          ![18, -18, 37, 1], ![12, -21, 36, 1], ![36, 0, 36, 6], ![11, -19, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -14, 39, 1], ![12, -20, 36, 2], ![16, -29, 32, 1], ![26, -30, 31, 1],
          ![28, -16, 37, 1], ![45, -36, 18, 9], ![24, -16, 36, 4], ![10, -15, 39, 1],
          ![18, -24, 35, 1], ![22, -20, 36, 2], ![18, -11, 40, 1], ![20, -14, 39, 1],
          ![26, -34, 29, 1], ![21, -14, 39, 1], ![68, 0, 0, 34], ![27, -31, 31, 1],
          ![30, -30, 30, 3], ![28, -46, 18, 2], ![18, -23, 36, 1], ![20, -25, 35, 1],
          ![18, -21, 37, 1], ![31, -29, 32, 1], ![42, -14, 28, 14], ![30, -18, 36, 3],
          ![18, -34, 30, 1], ![44, -20, 32, 4], ![15, -26, 35, 1], ![18, -26, 35, 1],
          ![16, -28, 34, 1], ![19, -28, 34, 1], ![20, -18, 38, 2], ![16, -30, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -18, 39, 1], ![22, -18, 38, 2], ![21, 0, 42, 3], ![13, -23, 37, 1],
          ![13, -13, 41, 1], ![19, -18, 39, 1], ![16, 0, 40, 8], ![11, -19, 39, 1],
          ![37, -31, 31, 1], ![18, -18, 36, 6], ![10, -11, 42, 1], ![28, -24, 36, 1],
          ![23, -23, 37, 1], ![15, -24, 37, 1], ![20, -20, 38, 2], ![35, -19, 37, 1],
          ![12, -20, 39, 1], ![12, -10, 42, 2], ![17, -30, 34, 1], ![20, -30, 34, 1],
          ![6, 9, 45, 3], ![40, -25, 34, 1], ![22, -38, 28, 2], ![28, -36, 30, 1],
          ![25, -19, 39, 1], ![24, -36, 28, 4], ![31, -29, 34, 1], ![18, -30, 33, 3],
          ![20, -34, 32, 1], ![7, 0, 42, 7], ![12, -12, 42, 2], ![36, -30, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -10, 43, 1], ![32, -32, 32, 2], ![15, -14, 42, 1], ![18, -28, 36, 1],
          ![20, -26, 37, 1], ![17, -30, 35, 1], ![72, 0, 0, 36], ![30, -34, 32, 1],
          ![22, -30, 35, 1], ![14, -6, 44, 2], ![11, -9, 44, 1], ![20, -20, 40, 1],
          ![14, -23, 39, 1], ![21, -36, 30, 3], ![34, -46, 22, 2], ![19, -23, 39, 1],
          ![28, -28, 36, 1], ![24, -40, 28, 2], ![23, -29, 36, 1], ![32, -20, 39, 1],
          ![77, -33, 11, 11], ![19, -33, 34, 1], ![30, -40, 28, 2], ![12, -22, 40, 1],
          ![36, -24, 36, 3], ![24, -8, 40, 8], ![11, -20, 41, 1], ![21, -35, 33, 1],
          ![16, -20, 41, 1], ![23, -38, 31, 1], ![16, -16, 42, 2], ![21, -33, 33, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![15, -25, 39, 1], ![32, -10, 42, 2], ![21, -34, 34, 1], ![74, 0, 0, 37],
          ![21, -29, 37, 1], ![25, -34, 34, 1], ![28, -44, 24, 4], ![31, -35, 33, 1],
          ![21, -15, 43, 1], ![22, -30, 36, 2], ![21, -15, 42, 3], ![8, -11, 45, 1],
          ![22, -21, 41, 1], ![27, -31, 36, 1], ![16, -18, 42, 2], ![22, -38, 32, 1],
          ![6, -4, 47, 1], ![30, -6, 42, 6], ![10, -15, 44, 1], ![36, -35, 33, 1],
          ![26, -21, 41, 1], ![15, -25, 40, 1], ![40, -50, 20, 2], ![32, -22, 40, 1],
          ![56, -7, 35, 7], ![28, -4, 44, 4], ![15, -21, 42, 1], ![32, -25, 39, 1],
          ![6, 6, 48, 3], ![11, -10, 46, 1], ![12, -20, 42, 2], ![23, -23, 41, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -28, 39, 1], ![76, 0, 0, 38], ![7, -11, 46, 1], ![48, -30, 33, 3],
          ![22, -12, 45, 1], ![28, -33, 36, 1], ![12, -12, 44, 4], ![27, -35, 35, 1],
          ![16, -20, 43, 1], ![14, -16, 44, 2], ![43, -29, 36, 1], ![16, -29, 39, 1],
          ![14, -18, 44, 1], ![32, -33, 36, 1], ![60, -60, -6, 6], ![21, -25, 41, 1],
          ![32, -35, 35, 1], ![14, -22, 42, 2], ![13, -16, 45, 1], ![23, -33, 37, 1],
          ![26, -29, 39, 1], ![36, -15, 42, 3], ![46, -32, 34, 2], ![16, -24, 42, 1],
          ![20, -30, 39, 1], ![20, -24, 40, 4], ![26, -35, 36, 1], ![26, -10, 46, 1],
          ![22, -37, 35, 1], ![25, -30, 39, 1], ![30, -30, 38, 2], ![42, 0, 42, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![78, 0, 0, 39], ![32, -40, 32, 2], ![25, -24, 42, 1], ![22, -36, 36, 1],
          ![26, -24, 42, 1], ![23, -29, 40, 1], ![48, -16, 32, 16], ![18, 0, 45, 9],
          ![8, -13, 47, 1], ![28, -46, 28, 2], ![30, -39, 34, 1], ![13, -19, 45, 1],
          ![18, -28, 41, 1], ![28, -29, 40, 1], ![32, -38, 34, 2], ![22, -30, 40, 1],
          ![10, -14, 47, 1], ![4, 0, 50, 2], ![39, -42, 30, 3], ![36, -25, 41, 1],
          ![12, -20, 45, 1], ![15, -20, 45, 1], ![24, -42, 32, 2], ![18, -29, 41, 1],
          ![16, -25, 43, 1], ![84, -36, 12, 12], ![14, -23, 44, 1], ![19, -33, 39, 1],
          ![21, -33, 39, 1], ![19, -23, 44, 1], ![36, -16, 44, 2], ![26, -16, 46, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -16, 47, 1], ![24, -26, 42, 2], ![17, -28, 42, 1], ![20, -21, 45, 1],
          ![39, -39, 33, 3], ![33, -28, 41, 1], ![32, -16, 44, 4], ![12, -22, 45, 1],
          ![20, -34, 39, 1], ![30, -30, 40, 2], ![21, -8, 49, 1], ![24, -18, 45, 3],
          ![25, -21, 45, 1], ![16, -29, 42, 1], ![44, -44, 30, 2], ![22, -22, 45, 1],
          ![21, -31, 41, 1], ![16, -28, 42, 2], ![20, -25, 44, 1], ![30, -34, 39, 1],
          ![25, -41, 35, 1], ![12, -21, 46, 1], ![66, -54, 12, 6], ![27, -31, 41, 1],
          ![25, -35, 39, 1], ![8, 0, 48, 8], ![21, -21, 42, 7], ![26, -40, 36, 1],
          ![15, -19, 47, 1], ![33, -3, 48, 3], ![26, -42, 34, 2], ![30, -35, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![82, 0, 0, 41], ![28, -36, 38, 2], ![31, -43, 34, 1], ![21, -19, 47, 1],
          ![28, -46, 32, 1], ![55, -44, 22, 11], ![12, -12, 48, 4], ![18, -33, 41, 1],
          ![27, -9, 45, 9], ![16, -26, 44, 2], ![27, -41, 36, 1], ![25, -19, 47, 1],
          ![22, -25, 45, 1], ![18, -11, 50, 1], ![36, -32, 40, 2], ![42, -24, 42, 3],
          ![16, -30, 43, 1], ![32, -40, 36, 2], ![21, -30, 43, 1], ![20, -21, 47, 1],
          ![18, -34, 41, 1], ![51, -17, 34, 17], ![38, -36, 38, 2], ![22, -15, 49, 1],
          ![20, -36, 40, 1], ![24, -24, 44, 4], ![21, -30, 42, 3], ![32, -53, 27, 1],
          ![28, -34, 41, 1], ![20, -29, 44, 1], ![30, -38, 38, 2], ![41, -45, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -38, 39, 1], ![84, 0, 0, 42], ![31, -30, 43, 1], ![17, -23, 47, 1],
          ![18, -23, 47, 1], ![27, -33, 42, 1], ![56, -32, 36, 4], ![33, -41, 37, 1],
          ![50, -40, 35, 1], ![42, -40, 36, 2], ![17, -26, 46, 1], ![20, -34, 42, 1],
          ![18, -18, 48, 3], ![21, -26, 46, 1], ![32, -16, 48, 2], ![22, -36, 41, 1],
          ![20, -24, 47, 1], ![20, -20, 48, 2], ![32, -37, 40, 1], ![36, -30, 42, 3],
          ![18, -29, 45, 1], ![13, -14, 51, 1], ![34, -32, 42, 2], ![30, -30, 44, 1],
          ![23, -29, 45, 1], ![60, -20, 40, 4], ![31, -36, 41, 1], ![18, -14, 51, 1],
          ![20, -20, 49, 1], ![36, -29, 44, 1], ![60, -6, 42, 6], ![22, -20, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -29, 45, 1], ![34, -46, 34, 2], ![15, -26, 47, 1], ![86, 0, 0, 43],
          ![22, -28, 46, 1], ![15, -12, 51, 3], ![64, -8, 40, 8], ![91, -39, 13, 13],
          ![16, -16, 51, 1], ![54, -30, 40, 2], ![18, -19, 50, 1], ![37, -43, 37, 1],
          ![18, -31, 45, 1], ![19, -33, 44, 1], ![16, -18, 50, 2], ![23, -31, 45, 1],
          ![48, -45, 33, 3], ![20, -32, 44, 2], ![17, -20, 50, 1], ![32, -47, 35, 1],
          ![14, -23, 49, 1], ![33, -36, 42, 1], ![26, -32, 44, 2], ![36, -18, 48, 3],
          ![16, -30, 46, 1], ![48, -40, 36, 4], ![21, -30, 46, 1], ![18, -18, 51, 1],
          ![35, -7, 49, 7], ![31, -49, 34, 1], ![26, -18, 50, 2], ![16, -24, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -30, 46, 1], ![24, -40, 40, 2], ![21, -30, 45, 3], ![12, -22, 50, 1],
          ![18, -19, 51, 1], ![17, -22, 50, 1], ![88, 0, 0, 44], ![21, -29, 47, 1],
          ![36, -35, 43, 1], ![54, -18, 36, 18], ![25, -24, 49, 1], ![16, -20, 51, 1],
          ![25, -29, 47, 1], ![27, -35, 44, 1], ![46, -2, 50, 2], ![22, -25, 49, 1],
          ![32, -28, 47, 1], ![16, -16, 52, 2], ![26, -39, 42, 1], ![12, -21, 51, 1],
          ![60, -48, 30, 3], ![31, -31, 46, 1], ![46, -38, 40, 2], ![26, -41, 41, 1],
          ![27, -41, 41, 1], ![48, 0, 48, 8], ![11, -19, 52, 1], ![36, -30, 45, 3],
          ![22, -21, 51, 1], ![35, -35, 44, 1], ![24, -16, 52, 2], ![30, -25, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -35, 45, 1], ![26, -22, 50, 2], ![38, -19, 50, 1], ![70, -70, -7, 7],
          ![26, -21, 51, 1], ![27, -33, 46, 1], ![60, -48, 24, 12], ![10, -11, 55, 1],
          ![13, -23, 51, 1], ![14, -24, 50, 2], ![27, -48, 37, 1], ![18, -34, 46, 1],
          ![16, -28, 49, 1], ![24, -27, 48, 3], ![20, -12, 54, 2], ![22, -23, 51, 1],
          ![18, -26, 50, 1], ![24, -24, 50, 2], ![27, -25, 50, 1], ![28, -34, 46, 1],
          ![26, -38, 44, 1], ![23, -26, 50, 1], ![34, -36, 44, 2], ![18, -33, 47, 1],
          ![30, -48, 36, 3], ![40, -40, 40, 4], ![22, -15, 54, 1], ![32, -43, 41, 1],
          ![22, -37, 45, 1], ![26, -35, 46, 1], ![24, -44, 40, 2], ![60, -42, 36, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![27, -37, 45, 1], ![10, 2, 58, 2], ![26, -39, 44, 1], ![30, -26, 50, 1],
          ![51, -35, 43, 1], ![21, -34, 47, 1], ![40, -24, 48, 4], ![22, -36, 46, 1],
          ![32, -37, 45, 1], ![14, -22, 52, 2], ![9, 0, 54, 9], ![31, -29, 49, 1],
          ![42, -35, 45, 1], ![21, -26, 51, 1], ![92, 0, 0, 46], ![30, -46, 40, 1],
          ![30, -34, 47, 1], ![36, 6, 54, 6], ![31, -36, 46, 1], ![52, -38, 42, 1],
          ![32, -36, 46, 1], ![22, -11, 56, 1], ![62, -50, 32, 2], ![60, -44, 37, 1],
          ![32, -40, 44, 1], ![28, 0, 56, 4], ![39, -28, 49, 1], ![26, -24, 52, 1],
          ![24, -24, 51, 3], ![17, -20, 54, 1], ![98, -42, 14, 14], ![30, -44, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -36, 47, 1], ![22, -18, 54, 2], ![57, -19, 38, 19], ![30, -42, 42, 3],
          ![26, -46, 41, 1], ![25, -30, 50, 1], ![24, -24, 48, 8], ![22, -40, 45, 1],
          ![28, -38, 46, 1], ![62, -28, 44, 2], ![27, -40, 45, 1], ![19, -33, 49, 1],
          ![21, -33, 49, 1], ![41, -36, 46, 1], ![48, -36, 42, 6], ![36, -46, 41, 1],
          ![16, -16, 56, 1], ![20, -30, 50, 2], ![23, -39, 46, 1], ![94, 0, 0, 47],
          ![28, -26, 52, 1], ![21, -33, 48, 3], ![16, -26, 52, 2], ![25, -41, 45, 1],
          ![32, -28, 51, 1], ![8, 12, 60, 4], ![14, -23, 54, 1], ![32, -50, 39, 1],
          ![30, -41, 45, 1], ![23, -38, 47, 1], ![30, -30, 50, 2], ![12, -18, 56, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block028Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![54, -24, 48, 3], ![16, -22, 54, 2], ![31, -43, 44, 1], ![40, -36, 47, 1],
          ![30, -34, 49, 1], ![77, -63, 14, 7], ![24, -40, 44, 4], ![30, -27, 51, 3],
          ![21, -31, 51, 1], ![34, -56, 34, 2], ![20, -29, 52, 1], ![21, -39, 47, 1],
          ![27, -35, 49, 1], ![17, -22, 55, 1], ![16, -28, 52, 2], ![27, -31, 51, 1],
          ![30, -44, 44, 1], ![28, -36, 48, 2], ![30, -45, 42, 3], ![18, -34, 50, 1],
          ![31, -39, 47, 1], ![23, -34, 50, 1], ![26, -28, 52, 2], ![22, 0, 55, 11],
          ![56, -40, 43, 1], ![96, 0, 0, 48], ![43, -39, 46, 1], ![28, -34, 50, 1],
          ![35, -39, 47, 1], ![12, -21, 56, 1], ![50, -50, 38, 2], ![40, -34, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block028_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 28
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block029Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![20, -10, 59, 1], ![44, -16, 54, 2], ![18, -31, 52, 1], ![23, -33, 51, 1],
          ![15, -15, 57, 3], ![23, -31, 52, 1], ![28, -48, 40, 4], ![28, -44, 45, 1],
          ![27, -33, 51, 1], ![22, -38, 48, 2], ![36, -29, 52, 1], ![72, -9, 45, 9],
          ![14, -13, 59, 1], ![33, -44, 45, 1], ![16, -26, 54, 2], ![20, -36, 50, 1],
          ![20, -25, 55, 1], ![40, -32, 50, 2], ![65, -52, 26, 13], ![28, -24, 55, 1],
          ![16, -28, 54, 1], ![19, -28, 54, 1], ![18, 6, 60, 6], ![25, -25, 55, 1],
          ![35, -41, 47, 1], ![48, -32, 48, 4], ![22, -23, 56, 1], ![20, -26, 55, 1],
          ![41, -53, 39, 1], ![39, -42, 45, 3], ![34, -10, 58, 2], ![38, -41, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block029_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 29
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block030Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![98, 0, 0, 49], ![12, 0, 62, 2], ![20, -29, 54, 1], ![44, -53, 39, 1],
          ![37, -45, 45, 1], ![28, -33, 52, 1], ![28, -44, 44, 4], ![30, -39, 49, 1],
          ![24, -33, 51, 3], ![22, -28, 54, 2], ![16, -25, 56, 1], ![22, -36, 51, 1],
          ![38, -36, 50, 1], ![17, -30, 54, 1], ![14, -2, 62, 2], ![30, -33, 51, 3],
          ![22, -30, 54, 1], ![32, -32, 52, 2], ![27, -40, 49, 1], ![36, -39, 49, 1],
          ![7, -11, 61, 1], ![21, -20, 58, 1], ![30, -28, 54, 2], ![27, -47, 45, 1],
          ![32, -36, 51, 1], ![28, -20, 56, 4], ![36, -39, 48, 3], ![32, -47, 45, 1],
          ![16, -24, 57, 1], ![19, -18, 59, 1], ![32, -16, 58, 2], ![20, -24, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block030_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 30
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block031Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -46, 46, 1], ![96, -48, 24, 6], ![31, -49, 44, 1], ![16, -19, 59, 1],
          ![36, -34, 52, 1], ![45, -36, 50, 1], ![40, -8, 56, 8], ![70, -7, 49, 7],
          ![22, -38, 51, 1], ![26, -12, 60, 2], ![17, -30, 55, 1], ![20, -30, 55, 1],
          ![54, 0, 54, 9], ![27, -40, 50, 1], ![44, -40, 48, 2], ![32, -26, 56, 1],
          ![30, -36, 52, 1], ![36, -38, 50, 2], ![36, -25, 56, 1], ![18, -30, 54, 3],
          ![18, -26, 57, 1], ![19, -33, 54, 1], ![42, -48, 44, 2], ![18, -31, 55, 1],
          ![33, -11, 55, 11], ![8, 8, 64, 4], ![23, -41, 50, 1], ![28, -39, 51, 1],
          ![36, -26, 56, 1], ![28, -41, 50, 1], ![36, -24, 54, 6], ![26, -43, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block031_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 31
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block032Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![37, -23, 57, 1], ![32, -60, 36, 2], ![27, -48, 46, 1], ![20, -34, 54, 1],
          ![22, -38, 52, 1], ![33, -30, 54, 3], ![64, -40, 44, 4], ![16, -30, 56, 1],
          ![26, -40, 51, 1], ![34, -40, 50, 2], ![47, -46, 46, 1], ![16, -4, 64, 1],
          ![18, -28, 57, 1], ![37, -48, 46, 1], ![36, -36, 52, 2], ![26, -44, 49, 1],
          ![102, 0, 0, 51], ![46, -38, 50, 2], ![22, -35, 54, 1], ![22, -20, 60, 1],
          ![39, -43, 49, 1], ![26, -39, 52, 1], ![40, -10, 60, 2], ![42, -69, 27, 3],
          ![16, -29, 57, 1], ![80, -80, -8, 8], ![30, -39, 52, 1], ![20, -24, 59, 1],
          ![36, -44, 49, 1], ![27, -31, 56, 1], ![26, -42, 50, 2], ![25, -45, 49, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block032_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 32
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block033Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -34, 55, 1], ![30, -42, 50, 2], ![63, -21, 42, 21], ![15, -25, 59, 1],
          ![17, -25, 59, 1], ![31, -31, 56, 1], ![48, -20, 56, 4], ![22, -22, 60, 1],
          ![28, -34, 55, 1], ![66, -30, 48, 6], ![23, -44, 50, 1], ![31, -29, 57, 1],
          ![28, -44, 50, 1], ![41, -34, 54, 1], ![36, -52, 44, 2], ![22, -35, 55, 1],
          ![31, -49, 47, 1], ![28, -26, 58, 2], ![23, -41, 52, 1], ![20, -31, 57, 1],
          ![30, -27, 57, 3], ![28, -41, 52, 1], ![22, -40, 52, 2], ![27, -43, 51, 1],
          ![28, -43, 51, 1], ![104, 0, 0, 52], ![51, -25, 56, 1], ![33, -27, 57, 3],
          ![38, -44, 50, 1], ![21, -38, 54, 1], ![24, -44, 50, 2], ![36, -54, 44, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block033_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 33
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block034Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -38, 54, 1], ![24, -16, 62, 2], ![15, -25, 60, 1], ![16, -30, 58, 1],
          ![35, -35, 55, 1], ![21, -30, 58, 1], ![24, 0, 60, 12], ![42, -58, 41, 1],
          ![16, -28, 59, 1], ![70, -56, 28, 14], ![43, -44, 50, 1], ![26, -30, 58, 1],
          ![22, -37, 55, 1], ![27, -27, 54, 9], ![32, -48, 48, 2], ![22, -33, 57, 1],
          ![23, -33, 57, 1], ![22, -38, 54, 2], ![23, -43, 52, 1], ![40, -35, 55, 1],
          ![42, -43, 51, 1], ![31, -39, 54, 1], ![24, -42, 52, 2], ![26, -45, 51, 1],
          ![30, -30, 57, 3], ![52, -56, 40, 4], ![39, -38, 54, 1], ![22, -36, 56, 1],
          ![22, -40, 54, 1], ![25, -40, 54, 1], ![44, -44, 50, 2], ![18, -15, 63, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block034_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 34
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block035Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -46, 50, 1], ![44, -36, 54, 2], ![17, -30, 59, 1], ![106, 0, 0, 53],
          ![26, -49, 49, 1], ![38, -43, 52, 1], ![112, -48, 16, 16], ![30, -34, 57, 1],
          ![26, -46, 51, 1], ![34, -24, 60, 2], ![33, -57, 42, 3], ![35, -49, 49, 1],
          ![37, -33, 57, 1], ![35, -19, 62, 1], ![34, -30, 58, 2], ![41, -45, 51, 1],
          ![36, -44, 52, 1], ![36, -54, 42, 6], ![23, -23, 62, 1], ![36, -46, 51, 1],
          ![42, -37, 55, 1], ![15, -24, 62, 1], ![34, -56, 44, 2], ![30, -50, 49, 1],
          ![32, -53, 47, 1], ![52, -52, 44, 4], ![23, -36, 57, 1], ![17, -15, 65, 1],
          ![18, -18, 63, 3], ![11, -19, 64, 1], ![52, -40, 52, 2], ![28, -36, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block035_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 35
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block036Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -40, 55, 1], ![40, -30, 58, 2], ![31, -55, 46, 1], ![48, -48, 48, 3],
          ![42, 7, 63, 7], ![37, -30, 59, 1], ![32, -24, 60, 4], ![18, -28, 61, 1],
          ![12, -20, 64, 1], ![66, -22, 44, 22], ![31, -54, 47, 1], ![19, -33, 59, 1],
          ![21, -33, 59, 1], ![26, -43, 54, 1], ![108, 0, 0, 54], ![30, -41, 55, 1],
          ![20, -26, 62, 1], ![26, -42, 54, 2], ![23, -31, 60, 1], ![30, -50, 50, 1],
          ![18, -29, 61, 1], ![21, -9, 66, 3], ![20, -30, 60, 2], ![22, -38, 57, 1],
          ![23, -29, 61, 1], ![88, -72, 16, 8], ![21, -34, 59, 1], ![35, -65, 39, 1],
          ![28, -38, 57, 1], ![25, -44, 54, 1], ![36, -42, 54, 2], ![38, -41, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block036_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 36
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block037Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![51, -69, 33, 3], ![16, -26, 62, 2], ![31, -44, 54, 1], ![46, -54, 47, 1],
          ![16, -16, 66, 1], ![30, -51, 50, 1], ![44, -4, 64, 4], ![36, -60, 42, 3],
          ![20, -35, 59, 1], ![32, -18, 64, 2], ![27, -41, 56, 1], ![56, -42, 49, 7],
          ![33, -29, 61, 1], ![19, -23, 64, 1], ![50, -30, 58, 2], ![31, -39, 57, 1],
          ![21, -31, 61, 1], ![20, -32, 60, 2], ![45, -60, 42, 3], ![36, -34, 59, 1],
          ![28, -28, 62, 1], ![20, -29, 62, 1], ![26, -32, 60, 2], ![27, -31, 61, 1],
          ![39, -53, 49, 1], ![36, -12, 60, 12], ![43, -51, 50, 1], ![38, -26, 62, 1],
          ![41, -53, 49, 1], ![33, -58, 46, 1], ![44, -50, 50, 2], ![31, -31, 61, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block037_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 37
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block038Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![40, -34, 59, 1], ![42, -62, 42, 2], ![15, -25, 64, 1], ![32, -51, 51, 1],
          ![24, -24, 63, 3], ![20, -25, 64, 1], ![56, -32, 56, 4], ![25, -41, 57, 1],
          ![36, -51, 51, 1], ![30, -22, 64, 2], ![27, -43, 56, 1], ![48, -15, 63, 3],
          ![25, -45, 55, 1], ![27, -35, 60, 1], ![44, -16, 64, 2], ![30, -45, 55, 1],
          ![37, -31, 61, 1], ![30, -38, 58, 2], ![23, -31, 62, 1], ![28, -33, 61, 1],
          ![30, -55, 49, 1], ![21, -40, 58, 1], ![42, -66, 36, 6], ![26, -40, 58, 1],
          ![26, -38, 59, 1], ![28, -40, 56, 4], ![47, -45, 54, 1], ![28, -44, 56, 1],
          ![38, -41, 57, 1], ![33, -45, 54, 3], ![36, -46, 54, 2], ![46, -51, 51, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block038_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 38
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block039Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -46, 55, 1], ![32, -56, 48, 2], ![39, -23, 64, 1], ![15, -25, 65, 1],
          ![17, -25, 65, 1], ![31, -48, 54, 1], ![112, 0, 0, 56], ![23, -43, 57, 1],
          ![24, -27, 63, 3], ![24, -26, 64, 2], ![11, 0, 66, 11], ![38, -44, 56, 1],
          ![26, -35, 61, 1], ![23, -33, 62, 1], ![42, -38, 58, 2], ![45, -9, 63, 9],
          ![33, -43, 57, 1], ![44, -46, 54, 2], ![27, -33, 62, 1], ![32, -47, 55, 1],
          ![31, -35, 61, 1], ![69, -23, 46, 23], ![34, -40, 58, 2], ![119, -51, 17, 17],
          ![37, -43, 57, 1], ![24, -24, 64, 4], ![60, -75, 30, 3], ![30, -40, 59, 1],
          ![26, -46, 56, 1], ![25, -34, 62, 1], ![20, -28, 64, 2], ![28, -26, 65, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block039_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 39
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block040Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -35, 61, 1], ![42, -6, 66, 6], ![31, -36, 61, 1], ![40, -39, 59, 1],
          ![26, 0, 65, 13], ![23, -39, 60, 1], ![48, -40, 56, 4], ![36, -46, 56, 1],
          ![30, -50, 54, 1], ![34, -52, 52, 2], ![50, -51, 52, 1], ![36, -28, 64, 1],
          ![18, -30, 63, 3], ![21, 7, 70, 7], ![50, -38, 58, 2], ![40, -44, 57, 1],
          ![17, -23, 67, 1], ![32, -28, 64, 2], ![17, -26, 66, 1], ![114, 0, 0, 57],
          ![22, -12, 70, 1], ![21, -26, 66, 1], ![42, -52, 52, 2], ![20, -36, 62, 1],
          ![42, -40, 59, 1], ![80, -8, 56, 8], ![25, -36, 62, 1], ![30, -40, 60, 1],
          ![28, -46, 57, 1], ![38, -39, 60, 1], ![18, -18, 66, 6], ![38, -49, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block040_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 40
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block041Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![28, -48, 56, 1], ![56, -46, 54, 2], ![47, -53, 52, 1], ![32, -48, 56, 1],
          ![31, -59, 49, 1], ![21, -24, 66, 3], ![20, -16, 68, 4], ![26, -43, 59, 1],
          ![32, -50, 55, 1], ![50, -40, 58, 2], ![47, -50, 54, 1], ![43, -49, 55, 1],
          ![31, -43, 59, 1], ![19, -33, 64, 1], ![24, -36, 62, 2], ![22, -28, 66, 1],
          ![90, -90, -9, 9], ![60, -70, 38, 2], ![28, -49, 56, 1], ![20, -31, 65, 1],
          ![30, -30, 65, 1], ![21, -40, 61, 1], ![34, -40, 60, 2], ![21, -33, 63, 3],
          ![26, -44, 59, 1], ![64, -60, 44, 4], ![27, -38, 62, 1], ![30, -44, 59, 1],
          ![20, -34, 64, 1], ![31, -40, 61, 1], ![44, -60, 48, 2], ![28, -48, 57, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block041_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 41
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block042Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -63, 47, 1], ![116, 0, 0, 58], ![69, -48, 51, 3], ![28, -26, 67, 1],
          ![26, -50, 56, 1], ![36, -53, 54, 1], ![48, -24, 64, 4], ![26, -41, 61, 1],
          ![112, -56, 28, 7], ![30, -36, 60, 6], ![37, -48, 57, 1], ![44, -43, 59, 1],
          ![30, -45, 59, 1], ![30, -39, 62, 1], ![26, -38, 62, 2], ![53, -49, 55, 1],
          ![38, -38, 62, 1], ![28, -46, 58, 2], ![39, -33, 64, 1], ![31, -49, 57, 1],
          ![45, -45, 57, 3], ![30, -35, 64, 1], ![34, -56, 52, 2], ![37, -45, 59, 1],
          ![35, -49, 57, 1], ![28, -40, 60, 4], ![48, -49, 56, 1], ![48, -60, 48, 3],
          ![40, -60, 50, 1], ![27, -31, 66, 1], ![22, -30, 66, 2], ![42, -60, 50, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block042_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 42
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block043Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -8, 72, 1], ![40, -20, 68, 2], ![31, -25, 68, 1], ![48, -58, 51, 1],
          ![26, -29, 67, 1], ![31, -31, 66, 1], ![72, -24, 48, 24], ![23, -43, 61, 1],
          ![61, -39, 59, 1], ![14, -20, 70, 2], ![27, -45, 60, 1], ![12, -22, 70, 1],
          ![30, -29, 67, 1], ![42, -69, 42, 3], ![24, -44, 60, 2], ![42, -28, 63, 7],
          ![118, 0, 0, 59], ![24, -36, 64, 2], ![36, -25, 68, 1], ![22, -22, 70, 1],
          ![40, -20, 69, 1], ![35, -41, 62, 1], ![30, -48, 58, 2], ![18, -31, 67, 1],
          ![48, -57, 51, 3], ![80, -64, 40, 4], ![28, -33, 66, 1], ![88, -11, 55, 11],
          ![20, -36, 65, 1], ![23, -36, 65, 1], ![46, -38, 62, 2], ![6, 0, 75, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block043_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 43
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block044Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -34, 66, 1], ![16, -22, 70, 2], ![23, -34, 66, 1], ![26, -50, 58, 1],
          ![42, -73, 41, 1], ![31, -50, 58, 1], ![48, -40, 60, 4], ![46, -63, 49, 1],
          ![28, -34, 66, 1], ![22, -28, 68, 2], ![36, -63, 48, 3], ![39, -13, 65, 13],
          ![22, -37, 65, 1], ![27, -47, 60, 1], ![24, -42, 62, 2], ![40, -46, 60, 1],
          ![27, -37, 65, 1], ![126, -54, 18, 18], ![31, -39, 64, 1], ![31, -49, 59, 1],
          ![18, -33, 67, 1], ![19, -28, 69, 1], ![30, -38, 64, 2], ![47, -43, 61, 1],
          ![35, -49, 59, 1], ![80, -64, 32, 16], ![25, -44, 62, 1], ![27, -33, 67, 1],
          ![54, -24, 66, 3], ![15, -26, 70, 1], ![34, -50, 58, 2], ![22, -36, 66, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block044_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 44
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block045Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -40, 64, 1], ![24, -24, 70, 2], ![63, -49, 56, 1], ![36, -39, 63, 3],
          ![21, -29, 69, 1], ![35, -44, 62, 1], ![32, -36, 64, 4], ![36, -46, 61, 1],
          ![26, -34, 67, 1], ![62, -68, 44, 2], ![77, -35, 56, 7], ![72, -43, 57, 1],
          ![23, -39, 65, 1], ![37, -50, 59, 1], ![48, -24, 66, 6], ![45, -49, 59, 1],
          ![28, -39, 65, 1], ![44, -50, 58, 2], ![28, -49, 60, 1], ![40, -50, 59, 1],
          ![42, -37, 65, 1], ![45, -45, 60, 3], ![26, -48, 60, 2], ![36, -28, 69, 1],
          ![33, -39, 65, 1], ![40, -64, 48, 4], ![35, -34, 67, 1], ![47, -53, 57, 1],
          ![22, -40, 65, 1], ![25, -46, 62, 1], ![36, -48, 60, 2], ![30, -30, 69, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block045_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 45
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block046Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![66, -66, 45, 3], ![40, -58, 54, 2], ![27, -38, 66, 1], ![28, -38, 66, 1],
          ![32, -48, 61, 1], ![33, -48, 61, 1], ![80, -56, 48, 4], ![24, -42, 63, 3],
          ![28, -36, 67, 1], ![14, -22, 72, 2], ![23, -29, 70, 1], ![30, -36, 67, 1],
          ![58, -43, 61, 1], ![26, -43, 64, 1], ![16, -28, 70, 2], ![38, -23, 71, 1],
          ![122, 0, 0, 61], ![28, 0, 70, 14], ![99, -81, 18, 9], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block046_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code 46
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Witnesses :
    Fin 47 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block027Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block028Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block029Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block030Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block031Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block032Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block033Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block034Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block035Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block036Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block037Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block038Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block039Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block040Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block041Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block042Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block043Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block044Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block045Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block046Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083_checked :
    ∀ b : Fin 47,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block027_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block028_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block029_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block030_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block031_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block032_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block033_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block034_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block035_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block036_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block037_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block038_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block039_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block040_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block041_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block042_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block043_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block044_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block045_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Block046_checked

/-- The checked finite certificate for representative 083. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative083_checked

/-- Escalation code for representative 084. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 3, 11)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 084. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 0, 1], ![4, 0, 0, 2], ![2, -1, 2, 1], ![6, 0, 0, 3], ![5, -4, 1, 1],
          ![4, -5, 1, 1], ![8, 0, 0, 4], ![5, -4, 3, 1], ![10, 0, 2, 1], ![4, -2, 4, 2],
          ![1, 1, 6, 1], ![4, 0, 6, 1], ![3, -4, 5, 1], ![7, -7, 3, 1], ![12, 0, 0, 6],
          ![5, -8, 3, 1], ![3, -2, 7, 1], ![10, -8, 2, 2], ![6, -9, 3, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 084. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Block000_checked

/-- The checked finite certificate for representative 084. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative084_checked

/-- Escalation code for representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 3, 12)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 0, 1], ![4, 0, 0, 2], ![3, 0, 2, 1], ![6, 0, 0, 3], ![3, -1, 3, 1],
          ![3, -4, 2, 1], ![8, 0, 0, 4], ![4, -4, 3, 1], ![2, 0, 5, 1], ![6, 0, 4, 2],
          ![9, -4, 3, 1], ![9, -5, 3, 1], ![8, -6, 3, 1], ![5, -8, 2, 1], ![12, 0, 0, 6],
          ![7, -5, 5, 1], ![12, -4, 4, 1], ![6, -2, 6, 2], ![2, 1, 8, 1], ![14, 0, 0, 7],
          ![12, -5, 5, 1], ![9, 0, 6, 3], ![6, -8, 4, 2], ![8, -5, 7, 1], ![4, -4, 8, 1],
          ![16, 0, 0, 8], ![4, -5, 8, 1], ![-2, 6, 10, 1], ![9, -7, 7, 1], ![5, -8, 7, 1],
          ![8, -8, 6, 2], ![10, -8, 7, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, 0, 0, 9], ![4, 0, 10, 2], ![3, -4, 10, 1], ![12, -4, 9, 1], ![5, -7, 9, 1],
          ![7, -9, 8, 1], ![12, 0, 8, 4], ![9, -3, 9, 3], ![8, -6, 10, 1],
          ![18, -8, 6, 2], ![7, -7, 10, 1], ![9, -9, 9, 1], ![10, -12, 7, 1],
          ![10, -11, 8, 1], ![18, -10, 6, 2], ![3, -1, 13, 1], ![22, 0, 0, 11],
          ![16, -12, 6, 2], ![9, -12, 6, 3], ![11, -11, 9, 1], ![12, -11, 9, 1],
          ![9, 6, 13, 1], ![10, -16, 4, 2], ![4, -5, 13, 1], ![4, -2, 14, 1],
          ![24, 0, 0, 12], ![5, -6, 13, 1], ![8, -6, 13, 1], ![4, -4, 14, 1],
          ![8, -9, 12, 1], ![14, -10, 10, 2], ![2, -2, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -14, 9, 1], ![24, -8, 8, 2], ![7, -12, 11, 1], ![26, 0, 0, 13],
          ![12, -12, 9, 3], ![11, -6, 14, 1], ![12, -4, 12, 4], ![7, -5, 15, 1],
          ![8, -10, 13, 1], ![4, 2, 16, 2], ![10, -15, 10, 1], ![6, 0, 15, 3],
          ![8, -11, 13, 1], ![15, -15, 10, 1], ![28, 0, 0, 14], ![13, -11, 13, 1],
          ![4, -2, 17, 1], ![24, -10, 10, 2], ![15, -13, 12, 1], ![18, -10, 13, 1],
          ![8, -9, 15, 1], ![7, -7, 16, 1], ![18, 0, 12, 6], ![4, -5, 17, 1],
          ![13, -9, 15, 1], ![12, -16, 8, 4], ![9, -14, 13, 1], ![12, -14, 13, 1],
          ![8, -11, 15, 1], ![27, -12, 9, 3], ![16, -10, 14, 2], ![9, -15, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -7, 17, 1], ![8, -8, 16, 2], ![9, -14, 14, 1], ![12, -14, 14, 1],
          ![12, -4, 18, 1], ![15, -17, 12, 1], ![32, 0, 0, 16], ![4, -4, 19, 1],
          ![27, -15, 9, 3], ![8, -10, 16, 2], ![9, -10, 17, 1], ![12, -12, 16, 1],
          ![2, -2, 20, 1], ![11, -16, 14, 1], ![-4, 12, 20, 2], ![24, -18, 9, 3],
          ![10, -15, 15, 1], ![18, -14, 14, 2], ![12, -9, 18, 1], ![34, 0, 0, 17],
          ![12, -2, 20, 1], ![21, 0, 14, 7], ![10, -16, 14, 2], ![12, -19, 13, 1],
          ![10, -13, 17, 1], ![16, -16, 12, 4], ![15, -24, 6, 3], ![22, -12, 16, 1],
          ![12, -17, 15, 1], ![15, -11, 18, 1], ![20, -16, 14, 2], ![20, -16, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -17, 15, 1], ![36, 0, 0, 18], ![18, -11, 18, 1], ![11, -11, 19, 1],
          ![13, -15, 17, 1], ![12, -17, 16, 1], ![8, 0, 20, 4], ![10, -12, 19, 1],
          ![12, -14, 18, 1], ![6, -8, 20, 2], ![4, -5, 22, 1], ![19, -15, 17, 1],
          ![21, -15, 15, 3], ![10, -11, 20, 1], ![24, -8, 18, 2], ![12, -20, 15, 1],
          ![38, 0, 0, 19], ![10, -14, 18, 2], ![15, -11, 20, 1], ![36, -12, 12, 3],
          ![14, -14, 19, 1], ![5, -8, 22, 1], ![14, -18, 16, 2], ![10, -8, 22, 1],
          ![9, -5, 23, 1], ![24, 0, 16, 8], ![8, -9, 22, 1], ![14, -24, 13, 1],
          ![8, -14, 20, 1], ![11, -16, 19, 1], ![18, -6, 18, 6], ![24, -17, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -19, 17, 1], ![16, -12, 20, 2], ![10, -15, 20, 1], ![10, -17, 19, 1],
          ![18, -14, 20, 1], ![6, 3, 24, 3], ![36, -16, 12, 4], ![12, -22, 16, 1],
          ![10, -16, 20, 1], ![14, -14, 20, 2], ![29, -14, 18, 1], ![14, -9, 23, 1],
          ![14, -12, 22, 1], ![13, -20, 18, 1], ![18, -18, 18, 2], ![8, -11, 23, 1],
          ![42, 0, 0, 21], ![20, -24, 14, 2], ![7, -9, 24, 1], ![8, -14, 22, 1],
          ![17, -19, 19, 1], ![13, -14, 22, 1], ![20, -22, 16, 2], ![36, -15, 15, 3],
          ![24, -10, 22, 1], ![36, -20, 12, 4], ![20, -21, 18, 1], ![18, -14, 22, 1],
          ![28, -14, 20, 1], ![11, -11, 24, 1], ![6, -2, 26, 2], ![12, -21, 19, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![25, -25, 15, 1], ![44, 0, 0, 22], ![27, 0, 18, 9], ![12, -20, 20, 1],
          ![10, -2, 27, 1], ![3, -4, 27, 1], ![32, -24, 12, 4], ![13, -15, 23, 1],
          ![14, -15, 23, 1], ![18, -24, 12, 6], ![15, -10, 25, 1], ![18, -25, 17, 1],
          ![10, -16, 23, 1], ![13, -16, 23, 1], ![22, -22, 18, 2], ![14, -14, 24, 1],
          ![12, -12, 25, 1], ![24, -22, 18, 2], ![34, -19, 18, 1], ![46, 0, 0, 23],
          ![24, -15, 21, 3], ![5, -8, 27, 1], ![18, 12, 26, 2], ![21, -7, 21, 7],
          ![14, -7, 27, 1], ![20, -32, 8, 4], ![19, -24, 19, 1], ![12, -12, 24, 3],
          ![14, -20, 22, 1], ![15, -26, 18, 1], ![8, -10, 26, 2], ![8, -10, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -15, 25, 1], ![8, -4, 28, 2], ![15, -17, 24, 1], ![15, -15, 25, 1],
          ![17, -19, 23, 1], ![28, -25, 18, 1], ![48, 0, 0, 24], ![20, -8, 27, 1],
          ![12, -4, 29, 1], ![10, -12, 26, 2], ![9, -12, 27, 1], ![14, -22, 22, 1],
          ![18, -20, 23, 1], ![12, -15, 24, 3], ![16, -12, 26, 2], ![9, -7, 29, 1],
          ![13, -21, 23, 1], ![8, -8, 28, 2], ![25, -32, 14, 1], ![18, -21, 23, 1],
          ![15, -13, 27, 1], ![19, -12, 27, 1], ![16, -18, 24, 2], ![7, -9, 29, 1],
          ![-6, 18, 30, 3], ![28, -20, 20, 4], ![19, -29, 18, 1], ![10, -6, 30, 1],
          ![9, -15, 27, 1], ![12, -21, 24, 1], ![4, -4, 30, 2], ![27, -21, 21, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -19, 25, 1], ![24, -28, 18, 2], ![22, -27, 20, 1], ![12, -20, 25, 1],
          ![12, -11, 29, 1], ![29, -30, 17, 1], ![48, -16, 16, 4], ![14, -14, 28, 1],
          ![10, -12, 29, 1], ![14, -24, 22, 2], ![15, -24, 21, 3], ![13, -21, 25, 1],
          ![15, -21, 25, 1], ![14, -15, 28, 1], ![52, 0, 0, 26], ![22, -24, 23, 1],
          ![24, -32, 17, 1], ![24, -24, 18, 6], ![21, -28, 14, 7], ![12, -22, 25, 1],
          ![19, -25, 23, 1], ![17, -22, 25, 1], ![22, -12, 28, 2], ![20, -33, 17, 1],
          ![18, -16, 28, 1], ![24, -8, 24, 8], ![17, -14, 29, 1], ![22, -22, 25, 1],
          ![30, -24, 21, 3], ![19, -14, 29, 1], ![14, -10, 30, 2], ![30, -22, 24, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -24, 24, 1], ![16, -20, 26, 2], ![33, 0, 22, 11], ![54, 0, 0, 27],
          ![18, -20, 27, 1], ![13, -14, 30, 1], ![8, 4, 32, 4], ![24, -32, 19, 1],
          ![10, -17, 29, 1], ![20, -30, 20, 2], ![10, -15, 30, 1], ![18, -14, 30, 1],
          ![8, -10, 32, 1], ![15, -15, 30, 1], ![12, 0, 30, 6], ![19, -17, 29, 1],
          ![14, -20, 28, 1], ![16, -22, 26, 2], ![13, -16, 30, 1], ![18, -20, 28, 1],
          ![26, -26, 24, 1], ![9, -12, 30, 3], ![30, -30, 20, 2], ![12, -19, 29, 1],
          ![14, -19, 29, 1], ![56, 0, 0, 28], ![7, -6, 34, 1], ![14, -12, 32, 1],
          ![24, -22, 27, 1], ![20, -21, 28, 1], ![26, -22, 26, 2], ![40, -33, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -12, 27, 3], ![8, -4, 34, 2], ![13, -24, 27, 1], ![10, -11, 33, 1],
          ![8, -14, 32, 1], ![25, -16, 30, 1], ![48, -20, 20, 4], ![15, -21, 27, 3],
          ![15, -11, 33, 1], ![30, -26, 24, 2], ![23, -24, 27, 1], ![14, -25, 27, 1],
          ![18, -14, 32, 1], ![14, -15, 32, 1], ![36, -20, 26, 2], ![12, -20, 30, 1],
          ![58, 0, 0, 29], ![16, -18, 30, 2], ![21, -27, 24, 3], ![34, -29, 23, 1],
          ![24, -25, 27, 1], ![9, -14, 33, 1], ![14, -14, 32, 2], ![28, -31, 23, 1],
          ![14, -14, 33, 1], ![36, 0, 24, 12], ![9, -12, 34, 1], ![24, -24, 28, 1],
          ![9, -15, 33, 1], ![19, -25, 28, 1], ![8, -10, 34, 2], ![20, -6, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![12, -22, 30, 1], ![26, -18, 30, 2], ![17, -22, 30, 1], ![10, -16, 33, 1],
          ![27, -9, 27, 9], ![25, -30, 25, 1], ![24, -32, 16, 8], ![20, -26, 28, 1],
          ![12, -14, 34, 1], ![18, -28, 26, 2], ![24, -17, 32, 1], ![24, -18, 30, 3],
          ![30, -20, 30, 1], ![18, -19, 32, 1], ![24, -28, 26, 2], ![25, -31, 25, 1],
          ![18, -11, 35, 1], ![16, -22, 30, 2], ![13, -24, 30, 1], ![18, -29, 27, 1],
          ![28, -28, 21, 7], ![11, -16, 34, 1], ![54, -24, 18, 6], ![23, -29, 27, 1],
          ![30, -31, 25, 1], ![32, -20, 28, 4], ![17, -16, 34, 1], ![14, -19, 33, 1],
          ![24, -35, 23, 1], ![21, -21, 30, 3], ![18, -30, 26, 2], ![8, -9, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![62, 0, 0, 31], ![20, -14, 34, 2], ![27, -26, 29, 1], ![14, -20, 33, 1],
          ![28, -24, 30, 1], ![15, -26, 30, 1], ![16, -16, 32, 4], ![10, -16, 35, 1],
          ![27, -27, 27, 3], ![18, -28, 28, 2], ![15, -16, 35, 1], ![13, -21, 33, 1],
          ![15, -21, 33, 1], ![14, -19, 34, 1], ![24, -28, 28, 2], ![30, -36, 21, 3],
          ![24, -20, 33, 1], ![24, -8, 36, 2], ![19, -19, 34, 1], ![17, -29, 29, 1],
          ![19, -29, 29, 1], ![39, 0, 26, 13], ![30, -34, 24, 2], ![24, -32, 27, 1],
          ![10, -13, 37, 1], ![64, 0, 0, 32], ![30, -33, 24, 3], ![14, 0, 35, 7],
          ![15, -13, 37, 1], ![12, -21, 34, 1], ![8, -8, 38, 2], ![13, -19, 35, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![35, -27, 29, 1], ![54, -30, 18, 6], ![12, -17, 36, 1], ![18, -19, 35, 1],
          ![20, -13, 37, 1], ![23, -25, 32, 1], ![16, -20, 32, 4], ![12, -20, 35, 1],
          ![14, -15, 37, 1], ![18, -20, 34, 2], ![17, -20, 35, 1], ![20, -22, 34, 1],
          ![9, -3, 39, 3], ![35, -32, 27, 1], ![24, -24, 32, 2], ![22, -6, 39, 1],
          ![14, -25, 33, 1], ![4, -4, 40, 2], ![15, -27, 32, 1], ![66, 0, 0, 33],
          ![12, -11, 39, 1], ![25, -30, 30, 1], ![22, -32, 28, 2], ![15, -17, 37, 1],
          ![24, -32, 29, 1], ![-8, 24, 40, 4], ![15, -26, 33, 1], ![18, -26, 33, 1],
          ![19, -17, 37, 1], ![23, -31, 30, 1], ![48, -36, 18, 6], ![22, -24, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![30, -22, 34, 1], ![20, -30, 30, 2], ![13, -16, 38, 1], ![29, -25, 33, 1],
          ![30, -20, 35, 1], ![27, -36, 18, 9], ![36, -28, 28, 4], ![12, -14, 39, 1],
          ![25, -17, 37, 1], ![24, -18, 36, 2], ![23, -15, 38, 1], ![30, -21, 35, 1],
          ![12, -22, 36, 1], ![17, -26, 34, 1], ![68, 0, 0, 34], ![20, -37, 27, 1],
          ![33, -33, 27, 3], ![24, -4, 40, 2], ![27, -34, 29, 1], ![20, -36, 28, 1],
          ![22, -22, 36, 1], ![11, -16, 39, 1], ![42, 0, 28, 14], ![36, -33, 27, 3],
          ![26, -26, 34, 1], ![20, -32, 28, 4], ![14, -19, 38, 1], ![22, -25, 35, 1],
          ![20, -38, 27, 1], ![5, -8, 42, 1], ![24, -38, 26, 2], ![15, -17, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -22, 37, 1], ![20, -26, 34, 2], ![27, 18, 39, 3], ![12, -12, 41, 1],
          ![19, -17, 39, 1], ![19, -30, 33, 1], ![32, -32, 24, 8], ![28, -41, 25, 1],
          ![29, -29, 33, 1], ![30, -48, 12, 6], ![22, -35, 30, 1], ![24, -22, 37, 1],
          ![26, -16, 39, 1], ![19, -29, 34, 1], ![44, -24, 32, 2], ![24, -20, 38, 1],
          ![18, -31, 33, 1], ![24, -34, 30, 2], ![12, -17, 40, 1], ![23, -31, 33, 1],
          ![12, -15, 39, 3], ![20, -33, 32, 1], ![30, -22, 36, 2], ![10, -12, 42, 1],
          ![22, -19, 39, 1], ![40, -32, 28, 4], ![22, -39, 28, 1], ![12, -6, 42, 3],
          ![24, -19, 39, 1], ![63, -28, 21, 7], ![40, -32, 30, 2], ![12, -21, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -29, 35, 1], ![34, -34, 30, 2], ![22, -27, 36, 1], ![27, -19, 39, 1],
          ![23, -29, 35, 1], ![22, -31, 34, 1], ![72, 0, 0, 36], ![14, -24, 38, 1],
          ![22, -21, 39, 1], ![36, -22, 36, 2], ![19, -24, 38, 1], ![12, -20, 40, 1],
          ![20, -30, 35, 1], ![15, -18, 39, 3], ![22, -22, 38, 2], ![20, -32, 34, 1],
          ![26, -21, 39, 1], ![26, -30, 34, 2], ![12, -9, 44, 1], ![19, -27, 37, 1],
          ![33, -11, 33, 11], ![15, -21, 40, 1], ![24, -34, 32, 2], ![20, -31, 35, 1],
          ![24, -18, 39, 3], ![16, 0, 40, 8], ![20, -21, 40, 1], ![33, -25, 37, 1],
          ![14, -24, 39, 1], ![17, -24, 39, 1], ![20, -24, 38, 2], ![12, -12, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![19, -35, 33, 1], ![24, -28, 36, 2], ![17, -32, 35, 1], ![74, 0, 0, 37],
          ![22, -32, 35, 1], ![25, -26, 38, 1], ![12, -16, 40, 4], ![28, -35, 33, 1],
          ![18, -29, 37, 1], ![8, -10, 44, 2], ![24, -27, 36, 3], ![28, -26, 38, 1],
          ![23, -29, 37, 1], ![15, -16, 43, 1], ![38, -30, 34, 2], ![24, -14, 43, 1],
          ![30, -26, 38, 1], ![42, -30, 30, 6], ![18, -19, 42, 1], ![12, -22, 41, 1],
          ![28, -29, 37, 1], ![17, -22, 41, 1], ![20, -22, 40, 2], ![14, -20, 42, 1],
          ![63, -35, 21, 7], ![48, -16, 36, 4], ![23, -19, 42, 1], ![15, -27, 39, 1],
          ![6, -6, 45, 3], ![19, -29, 38, 1], ![24, -40, 30, 2], ![34, -24, 39, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![33, -29, 37, 1], ![76, 0, 0, 38], ![24, -29, 38, 1], ![36, -42, 27, 3],
          ![12, -19, 43, 1], ![27, -36, 34, 1], ![20, -28, 36, 4], ![18, -26, 40, 1],
          ![18, -30, 38, 1], ![30, -22, 40, 2], ![15, -22, 42, 1], ![20, -32, 37, 1],
          ![29, -27, 39, 1], ![13, -20, 43, 1], ![72, -24, 24, 6], ![10, -8, 47, 1],
          ![10, -15, 45, 1], ![28, -28, 38, 2], ![19, -20, 43, 1], ![28, -30, 38, 1],
          ![20, -36, 35, 1], ![21, -36, 33, 3], ![10, -16, 44, 2], ![20, -33, 37, 1],
          ![10, -16, 45, 1], ![28, -36, 32, 4], ![24, -17, 44, 1], ![25, -33, 37, 1],
          ![20, -21, 43, 1], ![13, -24, 42, 1], ![20, -16, 44, 2], ![56, -42, 21, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![78, 0, 0, 39], ![18, -10, 46, 2], ![30, -31, 38, 1], ![18, -34, 37, 1],
          ![28, -20, 43, 1], ![23, -34, 37, 1], ![48, 0, 32, 16], ![36, -36, 27, 9],
          ![28, -14, 45, 1], ![16, -18, 44, 2], ![19, -25, 42, 1], ![22, -31, 39, 1],
          ![28, -21, 43, 1], ![12, -21, 44, 1], ![28, -48, 26, 2], ![28, -24, 42, 1],
          ![19, -35, 37, 1], ![16, -28, 40, 2], ![33, -18, 42, 3], ![27, -27, 41, 1],
          ![14, -24, 43, 1], ![19, -32, 39, 1], ![22, -32, 38, 2], ![14, -22, 44, 1],
          ![48, -26, 38, 1], ![36, -12, 36, 12], ![25, -32, 39, 1], ![12, -20, 45, 1],
          ![20, -22, 44, 1], ![15, -27, 42, 1], ![48, -34, 34, 2], ![9, -15, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -25, 43, 1], ![36, -38, 34, 2], ![23, -31, 40, 1], ![34, -35, 37, 1],
          ![21, -15, 45, 3], ![19, -35, 38, 1], ![32, -24, 40, 4], ![24, -25, 43, 1],
          ![18, -21, 45, 1], ![20, -30, 40, 2], ![5, -6, 50, 1], ![24, -30, 39, 3],
          ![20, -26, 43, 1], ![30, -31, 40, 1], ![20, -34, 38, 2], ![22, -34, 39, 1],
          ![10, -17, 47, 1], ![36, -28, 40, 2], ![27, -47, 30, 1], ![30, -37, 37, 1],
          ![32, -40, 35, 1], ![25, -36, 38, 1], ![12, 6, 48, 6], ![19, -17, 47, 1],
          ![20, -38, 37, 1], ![72, -32, 24, 8], ![35, -56, 14, 7], ![34, -37, 37, 1],
          ![30, -36, 38, 1], ![30, -45, 30, 3], ![24, -44, 32, 2], ![22, -14, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![82, 0, 0, 41], ![20, -32, 40, 2], ![33, -36, 38, 1], ![22, -32, 41, 1],
          ![18, -34, 40, 1], ![33, -44, 22, 11], ![28, -28, 40, 4], ![22, -42, 35, 1],
          ![18, 0, 45, 9], ![58, -28, 36, 2], ![35, -38, 37, 1], ![17, -29, 43, 1],
          ![19, -29, 43, 1], ![19, -27, 44, 1], ![28, -18, 46, 2], ![24, -33, 39, 3],
          ![24, -12, 49, 1], ![28, -24, 44, 2], ![22, -35, 40, 1], ![22, -25, 45, 1],
          ![12, -12, 50, 1], ![51, 0, 34, 17], ![26, -40, 36, 2], ![18, -30, 43, 1],
          ![25, -37, 39, 1], ![36, -36, 36, 4], ![45, -45, 30, 3], ![20, -26, 45, 1],
          ![24, -32, 42, 1], ![25, -32, 42, 1], ![16, -22, 46, 2], ![14, -22, 47, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![34, -17, 47, 1], ![84, 0, 0, 42], ![25, -26, 45, 1], ![18, -31, 43, 1],
          ![17, -27, 45, 1], ![20, -33, 42, 1], ![40, -48, 28, 4], ![28, -44, 35, 1],
          ![22, -27, 45, 1], ![14, -18, 48, 2], ![23, -40, 38, 1], ![38, -40, 37, 1],
          ![39, -33, 39, 3], ![27, -29, 44, 1], ![16, -28, 44, 2], ![34, -32, 42, 1],
          ![27, -27, 45, 1], ![34, -38, 38, 2], ![25, -42, 37, 1], ![12, -6, 51, 3],
          ![12, -19, 49, 1], ![15, -16, 50, 1], ![26, -28, 44, 2], ![17, -19, 49, 1],
          ![30, -45, 35, 1], ![40, -44, 32, 4], ![43, -30, 42, 1], ![18, -29, 45, 1],
          ![32, -39, 39, 1], ![22, -31, 44, 1], ![72, -30, 30, 6], ![23, -29, 45, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block023Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -25, 47, 1], ![48, -20, 44, 2], ![26, -31, 44, 1], ![86, 0, 0, 43],
          ![32, -12, 50, 1], ![45, -39, 36, 3], ![72, -40, 24, 8], ![39, -13, 39, 13],
          ![20, -32, 44, 1], ![40, -42, 36, 2], ![39, -20, 47, 1], ![24, -32, 44, 1],
          ![24, -34, 43, 1], ![25, -30, 45, 1], ![36, -28, 44, 2], ![32, -37, 41, 1],
          ![54, -30, 39, 3], ![56, -28, 40, 2], ![15, -22, 49, 1], ![18, -31, 45, 1],
          ![20, -31, 45, 1], ![19, -22, 49, 1], ![22, -22, 48, 2], ![24, -27, 45, 3],
          ![23, -35, 43, 1], ![12, -4, 52, 4], ![20, -37, 42, 1], ![32, -30, 45, 1],
          ![49, -35, 35, 7], ![38, -35, 42, 1], ![24, -42, 38, 2], ![29, -35, 43, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block023_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 23
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block024Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![32, -40, 40, 1], ![50, -50, 30, 2], ![21, -21, 48, 3], ![38, -29, 45, 1],
          ![20, -36, 43, 1], ![23, -36, 43, 1], ![88, 0, 0, 44], ![33, -35, 43, 1],
          ![20, -38, 42, 1], ![54, 0, 36, 18], ![25, -38, 42, 1], ![12, -22, 50, 1],
          ![32, -44, 38, 1], ![17, -22, 50, 1], ![24, -40, 40, 2], ![34, -44, 38, 1],
          ![30, -38, 42, 1], ![20, -4, 54, 2], ![15, -17, 52, 1], ![22, -22, 50, 1],
          ![12, -15, 51, 3], ![24, -45, 38, 1], ![6, -8, 54, 2], ![30, -26, 48, 1],
          ![39, -35, 43, 1], ![64, -48, 24, 8], ![35, -38, 42, 1], ![39, -27, 45, 3],
          ![24, -44, 39, 1], ![17, -26, 49, 1], ![26, -30, 46, 2], ![25, -47, 37, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block024_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 24
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block025Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -36, 44, 1], ![28, -30, 46, 2], ![27, -51, 34, 1], ![84, -28, 28, 7],
          ![28, -30, 47, 1], ![23, -40, 42, 1], ![36, -48, 24, 12], ![20, -35, 45, 1],
          ![15, -27, 49, 1], ![30, -20, 50, 2], ![20, -37, 44, 1], ![22, -42, 41, 1],
          ![24, -15, 53, 1], ![27, -42, 39, 3], ![36, -50, 34, 2], ![24, -39, 43, 1],
          ![18, -20, 52, 1], ![20, -32, 46, 2], ![19, -32, 47, 1], ![32, -42, 41, 1],
          ![29, -39, 43, 1], ![19, -14, 54, 1], ![26, -32, 46, 2], ![24, -30, 48, 1],
          ![36, -42, 39, 3], ![44, -44, 36, 4], ![27, -25, 50, 1], ![28, -36, 45, 1],
          ![26, -46, 39, 1], ![23, -40, 43, 1], ![28, -28, 48, 2], ![24, -33, 45, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block025_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 25
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block026Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![17, -29, 49, 1], ![24, -24, 50, 2], ![23, -31, 48, 1], ![22, -37, 45, 1],
          ![37, -39, 43, 1], ![48, -45, 38, 1], ![48, -44, 36, 4], ![27, -37, 45, 1],
          ![14, -20, 53, 1], ![68, -38, 36, 2], ![81, -36, 27, 9], ![30, -33, 47, 1],
          ![18, -34, 47, 1], ![30, -31, 48, 1], ![92, 0, 0, 46], ![28, -41, 43, 1],
          ![10, -15, 55, 1], ![48, -30, 42, 6], ![39, -29, 48, 1], ![15, -15, 55, 1],
          ![28, -34, 47, 1], ![34, -39, 44, 1], ![10, -16, 54, 2], ![20, -21, 53, 1],
          ![18, -24, 52, 1], ![36, 24, 52, 4], ![14, -19, 54, 1], ![23, -35, 47, 1],
          ![27, -45, 39, 3], ![47, -42, 41, 1], ![42, -14, 42, 14], ![18, -16, 55, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block026_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 26
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block027Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -39, 45, 1], ![28, -14, 54, 2], ![57, 0, 38, 19], ![30, -21, 51, 3],
          ![28, -39, 45, 1], ![39, -49, 38, 1], ![40, -64, 16, 8], ![22, -34, 48, 1],
          ![20, -30, 50, 1], ![38, -48, 38, 2], ![24, -25, 52, 1], ![42, -37, 45, 1],
          ![33, -39, 45, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block027_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code 27
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Witnesses :
    Fin 28 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block022Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block023Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block024Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block025Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block026Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block027Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085_checked :
    ∀ b : Fin 28,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block022_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block023_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block024_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block025_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block026_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Block027_checked

/-- The checked finite certificate for representative 085. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative085_checked

/-- Escalation code for representative 086. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 3, 13)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 086. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 0, 1], ![4, 0, 0, 2], ![4, -2, 1, 1], ![6, 0, 0, 3], ![3, 2, 3, 1],
          ![4, -2, 3, 1], ![8, 0, 0, 4], ![2, -2, 4, 1], ![4, 4, 4, 1], ![8, -4, 2, 2],
          ![2, -2, 5, 1], ![7, 0, 5, 1], ![7, -2, 5, 1], ![5, -7, 3, 1], ![12, 0, 0, 6],
          ![12, -2, 4, 1], ![7, -8, 3, 1], ![6, 4, 6, 2], ![8, -6, 5, 1], ![14, 0, 0, 7],
          ![4, 10, 4, 1], ![12, -6, 3, 3], ![8, -4, 6, 2], ![10, -6, 6, 1], ![3, 0, 9, 1],
          ![16, 0, 0, 8], ![2, -2, 9, 1], ![0, 4, 10, 1], ![7, -10, 5, 1], ![7, -3, 9, 1],
          ![4, -4, 8, 2], ![2, -2, 10, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 086. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, 0, 0, 9], ![8, 8, 8, 2], ![4, -6, 9, 1], ![8, -8, 8, 1], ![9, -6, 9, 1],
          ![5, -5, 10, 1], ![16, -8, 4, 4], ![9, 6, 9, 3], ![7, -8, 9, 1],
          ![4, -4, 10, 2], ![4, -1, 12, 1], ![14, -12, 6, 1], ![12, -10, 8, 1],
          ![2, 2, 13, 1], ![14, 0, 10, 2], ![9, -10, 9, 1], ![22, 0, 0, 11],
          ![14, -4, 10, 2], ![12, -6, 9, 3], ![17, -8, 9, 1], ![4, -6, 12, 1],
          ![8, -13, 8, 1], ![10, -14, 6, 2], ![12, -10, 10, 1], ![15, -16, 5, 1],
          ![24, 0, 0, 12], ![14, -8, 11, 1], ![3, 4, 15, 1], ![14, -6, 12, 1],
          ![8, -3, 14, 1], ![24, -4, 8, 2], ![15, -2, 13, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 086. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![7, 0, 15, 1], ![14, -16, 6, 2], ![8, -8, 13, 1], ![26, 0, 0, 13], ![6, -6, 12, 3],
          ![12, -8, 13, 1], ![12, 8, 12, 4], ![16, -18, 6, 1], ![15, -12, 11, 1],
          ![16, -12, 10, 2], ![10, -10, 13, 1], ![12, 12, 12, 3], ![13, 6, 15, 1],
          ![10, -6, 15, 1], ![28, 0, 0, 14], ![15, -10, 13, 1], ![10, -16, 10, 1],
          ![8, 20, 8, 2], ![10, -12, 13, 1], ![0, 8, 18, 1], ![8, -6, 16, 1],
          ![8, -9, 15, 1], ![24, -12, 6, 6], ![16, 2, 16, 1], ![13, -16, 11, 1],
          ![16, -8, 12, 4], ![10, -10, 15, 1], ![12, -12, 14, 1], ![18, -10, 14, 1],
          ![6, -6, 15, 3], ![20, -12, 12, 2], ![15, -10, 15, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 086. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -16, 12, 1], ![6, 0, 18, 2], ![5, -5, 18, 1], ![16, -8, 16, 1],
          ![-2, 6, 20, 1], ![10, -5, 18, 1], ![32, 0, 0, 16], ![20, -6, 16, 1],
          ![21, 0, 15, 3], ![4, -4, 18, 2], ![9, -7, 18, 1], ![10, -12, 16, 1],
          ![21, -18, 11, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 086. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Witnesses :
    Fin 4 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block003Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086_checked :
    ∀ b : Fin 4,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Block003_checked

/-- The checked finite certificate for representative 086. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative086_checked

/-- Escalation code for representative 087. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 4, 1)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 087. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 0, 2, 1], ![4, 0, 4, 2], ![5, 2, 2, 1], ![6, 0, 6, 3], ![6, -1, 4, 1],
          ![1, 2, 6, 1], ![8, 0, 8, 4], ![6, -3, 5, 1], ![5, -4, 5, 1], ![10, 4, 4, 2],
          ![7, -6, 4, 1], ![7, 0, 7, 1], ![4, -5, 6, 1], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 087. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Block000_checked

/-- The checked finite certificate for representative 087. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative087_checked

/-- Escalation code for representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 4, 2)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![1, 1, 2, 1], ![2, 2, 4, 2], ![1, 2, 4, 1], ![3, 3, 6, 3], ![2, 0, 5, 1],
          ![5, 0, 5, 1], ![4, 4, 8, 4], ![9, -5, 2, 1], ![8, -4, 4, 1], ![2, 4, 8, 2],
          ![5, -5, 5, 1], ![0, 2, 8, 1], ![6, -2, 7, 1], ![10, -5, 5, 1], ![6, 6, 12, 6],
          ![11, -7, 4, 1], ![5, -3, 8, 1], ![4, 0, 10, 2], ![3, -2, 9, 1], ![7, 7, 14, 7],
          ![2, 0, 10, 1], ![3, 6, 12, 3], ![10, 0, 10, 2], ![8, -4, 9, 1], ![5, -7, 8, 1],
          ![8, 8, 16, 8], ![5, -4, 10, 1], ![9, -3, 10, 1], ![5, -5, 10, 1],
          ![5, -3, 11, 1], ![18, -10, 4, 2], ![6, -8, 9, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block001Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![9, 9, 18, 9], ![16, -8, 8, 2], ![9, -10, 8, 1], ![8, -2, 12, 1], ![6, -8, 10, 1],
          ![9, -8, 10, 1], ![4, 8, 16, 4], ![6, 0, 15, 3], ![8, -5, 12, 1],
          ![10, -10, 10, 2], ![3, -4, 13, 1], ![10, -8, 11, 1], ![6, -7, 12, 1],
          ![0, 5, 15, 1], ![0, 4, 16, 2], ![6, -3, 14, 1], ![11, 11, 22, 11],
          ![12, -4, 14, 2], ![15, 0, 15, 3], ![21, -3, 10, 1], ![10, -9, 12, 1],
          ![5, -8, 13, 1], ![20, -10, 10, 2], ![10, -8, 13, 1], ![6, -4, 15, 1],
          ![12, 12, 24, 12], ![5, -5, 15, 1], ![10, -4, 15, 1], ![6, -8, 14, 1],
          ![9, -10, 13, 1], ![22, -14, 8, 2], ![4, 0, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block001_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 1
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block002Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -9, 14, 1], ![10, -6, 16, 2], ![3, -2, 17, 1], ![13, 13, 26, 13],
          ![27, -15, 6, 3], ![9, -12, 13, 1], ![8, 0, 20, 4], ![6, -4, 17, 1],
          ![9, -11, 14, 1], ![6, -4, 18, 2], ![10, -13, 13, 1], ![24, -12, 12, 3],
          ![8, -12, 14, 1], ![11, -12, 14, 1], ![14, 14, 28, 14], ![14, -15, 12, 1],
          ![24, -10, 12, 1], ![4, 0, 20, 2], ![14, -5, 17, 1], ![8, -5, 18, 1],
          ![9, -5, 18, 1], ![4, -3, 19, 1], ![6, 12, 24, 6], ![10, -18, 11, 1],
          ![5, -7, 18, 1], ![20, 0, 20, 4], ![16, -7, 17, 1], ![8, -10, 17, 1],
          ![24, -12, 13, 1], ![15, -15, 15, 3], ![16, -8, 18, 2], ![6, -3, 20, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block002_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 2
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block003Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -9, 18, 1], ![10, -14, 16, 2], ![8, -7, 19, 1], ![28, -10, 13, 1],
          ![8, -12, 17, 1], ![11, -12, 17, 1], ![16, 16, 32, 16], ![13, -17, 14, 1],
          ![0, 6, 24, 3], ![10, -8, 20, 2], ![21, -9, 17, 1], ![14, -8, 19, 1],
          ![18, -17, 14, 1], ![9, -12, 18, 1], ![18, -6, 20, 2], ![18, -6, 21, 3],
          ![23, -5, 18, 1], ![10, -10, 20, 2], ![9, -11, 19, 1], ![17, 17, 34, 17],
          ![10, -9, 20, 1], ![7, 14, 28, 7], ![10, -6, 22, 2], ![8, -14, 18, 1],
          ![10, -10, 20, 1], ![36, -20, 8, 4], ![30, -15, 15, 3], ![16, -9, 20, 1],
          ![24, -18, 14, 1], ![15, -10, 20, 1], ![12, -16, 18, 2], ![6, -7, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block003_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 3
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block004Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![8, -7, 22, 1], ![18, 18, 36, 18], ![20, -19, 15, 1], ![4, -1, 24, 1],
          ![18, -15, 18, 1], ![9, -5, 23, 1], ![32, -16, 16, 4], ![6, -9, 22, 1],
          ![4, -3, 24, 1], ![18, -20, 16, 2], ![5, -7, 23, 1], ![10, -14, 20, 1],
          ![33, -21, 12, 3], ![5, 0, 25, 1], ![16, -4, 24, 2], ![10, -18, 18, 1],
          ![19, 19, 38, 19], ![12, -16, 20, 2], ![28, -15, 17, 1], ![15, -9, 24, 3],
          ![15, -15, 20, 1], ![21, -19, 17, 1], ![18, -16, 20, 2], ![8, -10, 23, 1],
          ![20, -9, 22, 1], ![8, 16, 32, 8], ![5, -5, 25, 1], ![13, -7, 24, 1],
          ![16, -18, 19, 1], ![13, -20, 18, 1], ![12, 0, 30, 6], ![18, -12, 22, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block004_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 4
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block005Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -8, 24, 1], ![16, -10, 24, 2], ![13, -22, 17, 1], ![16, -22, 17, 1],
          ![10, -3, 26, 1], ![9, -6, 27, 3], ![20, -20, 20, 4], ![14, -26, 14, 1],
          ![9, -11, 24, 1], ![6, -8, 26, 2], ![6, -9, 25, 1], ![21, -7, 24, 1],
          ![8, -14, 23, 1], ![21, -18, 20, 1], ![20, -16, 22, 2], ![19, -15, 22, 1],
          ![21, 21, 42, 21], ![12, -14, 24, 2], ![9, -15, 23, 1], ![11, -17, 22, 1],
          ![13, -17, 22, 1], ![15, -10, 25, 1], ![0, 10, 30, 2], ![6, 0, 30, 3],
          ![8, -14, 24, 1], ![0, 8, 32, 4], ![13, -14, 24, 1], ![22, -20, 20, 1],
          ![14, 3, 28, 1], ![21, -9, 25, 1], ![12, -6, 28, 2], ![26, -24, 17, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block005_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 5
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block006Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![18, -14, 24, 1], ![22, 22, 44, 22], ![9, 18, 36, 9], ![16, -19, 22, 1],
          ![14, -25, 18, 1], ![11, -14, 25, 1], ![24, -8, 28, 4], ![13, -5, 28, 1],
          ![5, -7, 28, 1], ![30, 0, 30, 6], ![3, -4, 29, 1], ![11, -17, 24, 1],
          ![10, -13, 26, 1], ![13, -19, 23, 1], ![42, -6, 20, 2], ![14, -7, 28, 1],
          ![15, -13, 26, 1], ![20, -18, 24, 2], ![11, -18, 24, 1], ![23, 23, 46, 23],
          ![24, -12, 27, 3], ![20, -15, 25, 1], ![10, -16, 26, 2], ![14, 0, 35, 7],
          ![18, -20, 23, 1], ![40, -20, 20, 4], ![13, -10, 28, 1], ![15, -21, 24, 3],
          ![5, -5, 30, 1], ![11, -8, 29, 1], ![20, -16, 26, 2], ![10, -14, 27, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block006_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 6
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block007Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![14, -18, 25, 1], ![12, -8, 30, 2], ![29, -20, 22, 1], ![16, -3, 30, 1],
          ![14, -22, 23, 1], ![9, -15, 27, 1], ![24, 24, 48, 24], ![10, -13, 28, 1],
          ![27, -25, 20, 1], ![10, -10, 30, 2], ![9, -11, 29, 1], ![15, -13, 28, 1],
          ![10, -18, 26, 1], ![15, -12, 30, 3], ![20, -8, 30, 2], ![8, -12, 29, 1],
          ![11, -9, 30, 1], ![12, -16, 28, 2], ![13, -12, 29, 1], ![9, -15, 28, 1],
          ![10, -10, 30, 1], ![9, -13, 29, 1], ![18, -20, 26, 2], ![22, -20, 25, 1],
          ![27, -9, 30, 3], ![44, -28, 16, 4], ![23, -22, 24, 1], ![8, -14, 29, 1],
          ![19, -23, 24, 1], ![13, -14, 29, 1], ![8, 0, 34, 2], ![15, -15, 30, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block007_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 7
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block008Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -22, 24, 1], ![16, -18, 28, 2], ![27, -20, 25, 1], ![15, -17, 28, 1],
          ![9, -13, 30, 1], ![3, -4, 33, 1], ![20, -12, 32, 4], ![14, -13, 30, 1],
          ![10, -18, 28, 1], ![6, -4, 34, 2], ![15, -9, 33, 3], ![22, -30, 20, 1],
          ![6, -9, 32, 1], ![23, -14, 29, 1], ![26, 26, 52, 26], ![16, -24, 25, 1],
          ![13, -19, 28, 1], ![54, -30, 12, 6], ![35, 0, 35, 7], ![14, -26, 24, 1],
          ![15, -23, 26, 1], ![18, -17, 29, 1], ![18, -24, 26, 2], ![8, -4, 34, 1],
          ![14, -20, 28, 1], ![16, 0, 40, 8], ![21, -17, 29, 1], ![18, -20, 28, 1],
          ![18, -24, 27, 3], ![19, -18, 29, 1], ![12, -8, 34, 2], ![22, -15, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block008_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 8
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block009Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![21, -27, 24, 1], ![18, -22, 28, 2], ![11, 22, 44, 11], ![27, 27, 54, 27],
          ![26, -14, 30, 1], ![13, -10, 33, 1], ![12, -8, 36, 4], ![14, -18, 30, 1],
          ![14, -22, 28, 1], ![20, -26, 26, 2], ![11, -14, 32, 1], ![16, -24, 27, 1],
          ![30, -23, 26, 1], ![9, -12, 33, 1], ![48, -24, 24, 6], ![15, -19, 30, 1],
          ![9, -15, 32, 1], ![16, -24, 28, 2], ![15, -12, 33, 1], ![24, -22, 28, 1],
          ![16, -28, 25, 1], ![27, -30, 24, 3], ![22, -24, 28, 2], ![18, -15, 32, 1],
          ![16, -22, 29, 1], ![28, 28, 56, 28], ![31, -18, 29, 1], ![18, -24, 28, 1],
          ![20, -20, 30, 1], ![21, -22, 29, 1], ![28, -30, 24, 2], ![13, -17, 32, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block009_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 9
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block010Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -6, 36, 3], ![48, -20, 24, 2], ![13, -15, 33, 1], ![24, -15, 32, 1],
          ![9, -13, 34, 1], ![21, -23, 29, 1], ![8, 0, 40, 4], ![18, -24, 30, 3],
          ![28, -10, 33, 1], ![28, -10, 34, 2], ![21, -27, 27, 1], ![24, -25, 28, 1],
          ![30, -19, 30, 1], ![21, -12, 34, 1], ![16, -10, 36, 2], ![14, -23, 30, 1],
          ![29, 29, 58, 29], ![18, -10, 36, 2], ![27, -24, 30, 3], ![28, -25, 28, 1],
          ![26, -17, 32, 1], ![9, -13, 35, 1], ![8, -6, 38, 2], ![19, -27, 28, 1],
          ![20, -27, 28, 1], ![12, 24, 48, 12], ![3, -4, 38, 1], ![14, -26, 29, 1],
          ![10, -14, 35, 1], ![19, -26, 29, 1], ![20, -36, 22, 2], ![26, -13, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block010_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 10
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block011Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![11, -17, 34, 1], ![10, -14, 36, 2], ![10, -9, 37, 1], ![16, -17, 34, 1],
          ![18, 0, 45, 9], ![16, -27, 29, 1], ![40, 0, 40, 8], ![14, -20, 33, 1],
          ![16, -22, 32, 1], ![32, -14, 34, 2], ![13, -10, 37, 1], ![24, -15, 36, 3],
          ![25, -25, 30, 1], ![21, -22, 32, 1], ![16, -20, 34, 2], ![16, -28, 29, 1],
          ![13, -19, 34, 1], ![48, -24, 26, 2], ![21, -28, 29, 1], ![8, -9, 38, 1],
          ![63, -35, 14, 7], ![19, -30, 28, 1], ![30, -30, 30, 6], ![24, -18, 34, 1],
          ![14, -22, 33, 1], ![32, -16, 36, 4], ![18, -29, 29, 1], ![18, -32, 27, 1],
          ![16, -18, 35, 1], ![9, -12, 39, 3], ![12, -6, 40, 2], ![16, -28, 30, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block011_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 11
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block012Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![31, 31, 62, 31], ![16, -18, 36, 2], ![21, -28, 30, 1], ![24, -22, 33, 1],
          ![18, -25, 32, 1], ![20, -23, 33, 1], ![20, -28, 32, 4], ![10, -5, 40, 1],
          ![30, -24, 33, 3], ![16, -14, 38, 2], ![13, -24, 33, 1], ![10, -18, 36, 1],
          ![18, -24, 33, 1], ![15, -18, 36, 1], ![56, -20, 26, 2], ![18, -21, 36, 3],
          ![20, -20, 35, 1], ![16, -24, 34, 2], ![23, -24, 33, 1], ![16, -23, 34, 1],
          ![41, -37, 22, 1], ![13, 26, 52, 13], ![22, -24, 34, 2], ![18, -27, 32, 1],
          ![21, -23, 34, 1], ![32, 32, 64, 32], ![0, 15, 45, 3], ![56, -28, 28, 7],
          ![14, -15, 38, 1], ![23, -32, 29, 1], ![26, -34, 28, 2], ![6, -2, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block012_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 12
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block013Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![10, -10, 40, 1], ![0, 12, 48, 6], ![14, -13, 39, 1], ![36, -24, 32, 1],
          ![28, -32, 29, 1], ![16, -23, 35, 1], ![20, -16, 40, 4], ![6, -4, 42, 1],
          ![29, -23, 34, 1], ![42, -18, 34, 2], ![20, -27, 33, 1], ![16, -29, 32, 1],
          ![18, -9, 42, 3], ![20, -19, 37, 1], ![28, -16, 38, 2], ![14, -26, 34, 1],
          ![19, -17, 38, 1], ![36, -34, 28, 2], ![15, -28, 33, 1], ![33, 33, 66, 33],
          ![20, -28, 33, 1], ![34, -25, 33, 1], ![18, -24, 36, 2], ![15, -23, 36, 1],
          ![16, -13, 40, 1], ![36, -12, 40, 4], ![11, -14, 40, 1], ![20, -23, 36, 1],
          ![24, -20, 37, 1], ![18, -29, 33, 1], ![36, -12, 42, 6], ![23, -27, 34, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block013_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 13
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block014Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![16, -7, 42, 1], ![46, -10, 36, 2], ![13, -20, 38, 1], ![18, -22, 37, 1],
          ![16, -28, 34, 1], ![45, 0, 45, 9], ![20, -20, 40, 4], ![16, -18, 39, 1],
          ![18, -30, 33, 1], ![18, -22, 38, 2], ![23, -22, 37, 1], ![20, -15, 40, 1],
          ![24, -36, 29, 1], ![13, -19, 39, 1], ![34, 34, 68, 34], ![18, -29, 34, 1],
          ![63, -9, 30, 3], ![20, -18, 40, 2], ![26, -17, 39, 1], ![23, -29, 34, 1],
          ![14, -22, 38, 1], ![11, -12, 42, 1], ![14, 28, 56, 14], ![30, -27, 36, 3],
          ![36, -24, 35, 1], ![20, -12, 44, 4], ![26, -37, 29, 1], ![16, -18, 40, 1],
          ![8, -10, 43, 1], ![14, -25, 37, 1], ![16, -28, 36, 2], ![20, -32, 33, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block014_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 14
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block015Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![26, -28, 35, 1], ![20, -20, 40, 2], ![15, -24, 39, 3], ![16, -19, 40, 1],
          ![35, -35, 30, 1], ![21, -34, 32, 1], ![72, -40, 16, 8], ![16, -14, 42, 1],
          ![20, -19, 40, 1], ![60, -30, 30, 6], ![26, -29, 35, 1], ![20, -28, 36, 1],
          ![14, -15, 42, 1], ![31, -24, 37, 1], ![32, -18, 40, 2], ![22, -30, 35, 1],
          ![20, -20, 40, 1], ![48, -36, 28, 2], ![16, -27, 37, 1], ![19, -25, 38, 1],
          ![30, -24, 39, 3], ![21, -27, 37, 1], ![30, -20, 40, 2], ![8, -14, 43, 1],
          ![23, -25, 38, 1], ![24, -32, 36, 4], ![35, -24, 37, 1], ![18, -12, 45, 3],
          ![30, -30, 35, 1], ![35, -35, 35, 7], ![12, -14, 44, 2], ![18, -17, 42, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block015_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 15
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block016Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -33, 34, 1], ![16, -14, 44, 2], ![10, -9, 45, 1], ![25, -39, 30, 1],
          ![21, -17, 42, 1], ![24, -35, 33, 1], ![36, 36, 72, 36], ![19, -27, 38, 1],
          ![20, -27, 38, 1], ![40, -38, 30, 2], ![21, -29, 37, 1], ![21, -23, 40, 1],
          ![15, -19, 42, 1], ![15, -15, 45, 3], ![8, -2, 48, 2], ![14, -26, 39, 1],
          ![16, -24, 40, 1], ![36, -30, 36, 2], ![24, -15, 43, 1], ![18, -30, 37, 1],
          ![22, 0, 55, 11], ![26, -33, 35, 1], ![18, -10, 46, 2], ![10, -18, 43, 1],
          ![30, -12, 45, 3], ![64, -32, 32, 8], ![16, -27, 39, 1], ![25, -19, 42, 1],
          ![18, -29, 38, 1], ![21, -27, 39, 1], ![12, -18, 44, 2], ![18, -24, 42, 3]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block016_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 16
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block017Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![23, -29, 38, 1], ![8, -6, 48, 2], ![19, -36, 34, 1], ![37, 37, 74, 37],
          ![25, -25, 40, 1], ![30, -37, 33, 1], ![36, -40, 32, 4], ![18, -30, 38, 1],
          ![16, -17, 44, 1], ![10, -14, 46, 2], ![27, -30, 39, 3], ![24, -28, 39, 1],
          ![24, -30, 38, 1], ![11, -18, 44, 1], ![20, -28, 40, 2], ![21, -37, 34, 1],
          ![16, -18, 44, 1], ![66, -42, 24, 6], ![41, -23, 39, 1], ![23, -17, 44, 1],
          ![28, -32, 37, 1], ![20, -15, 45, 1], ![10, 0, 50, 2], ![30, -18, 43, 1],
          ![0, 14, 56, 7], ![32, -8, 48, 4], ![15, -24, 42, 1], ![35, -33, 36, 1],
          ![12, 0, 51, 3], ![39, -30, 37, 1], ![20, -36, 36, 2], ![20, -32, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block017_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 17
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block018Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -28, 40, 1], ![38, 38, 76, 38], ![39, -36, 34, 1], ![24, -27, 42, 3],
          ![14, -25, 42, 1], ![25, -24, 42, 1], ![24, -32, 40, 4], ![21, -29, 40, 1],
          ![26, -34, 37, 1], ![56, -30, 34, 2], ![20, -23, 43, 1], ![20, -33, 38, 1],
          ![25, -29, 40, 1], ![21, -18, 45, 1], ![30, -18, 48, 6], ![25, -33, 38, 1],
          ![26, -42, 32, 1], ![30, -30, 40, 2], ![13, -22, 44, 1], ![18, -32, 39, 1],
          ![36, -22, 42, 1], ![9, -6, 51, 3], ![42, -38, 34, 2], ![18, -34, 38, 1],
          ![31, -29, 40, 1], ![36, -32, 40, 4], ![14, -25, 43, 1], ![34, -18, 44, 1],
          ![14, -23, 44, 1], ![21, -39, 35, 1], ![16, -20, 46, 2], ![42, -14, 49, 7]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block018_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 18
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block019Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![39, 39, 78, 39], ![40, -18, 44, 2], ![25, -42, 33, 1], ![20, -38, 36, 1],
          ![19, -35, 38, 1], ![26, -33, 39, 1], ![16, 32, 64, 16], ![81, -45, 18, 9],
          ![18, -24, 44, 1], ![10, -10, 50, 2], ![21, -37, 37, 1], ![28, -35, 38, 1],
          ![18, -34, 39, 1], ![26, -37, 37, 1], ![26, -14, 48, 2], ![31, -27, 42, 1],
          ![16, -29, 42, 1], ![32, -36, 38, 2], ![27, -36, 39, 3], ![40, -33, 38, 1],
          ![28, -34, 39, 1], ![34, -33, 39, 1], ![26, -40, 36, 2], ![25, -29, 42, 1],
          ![24, -33, 40, 1], ![24, 0, 60, 12], ![23, -14, 48, 1], ![14, -26, 44, 1],
          ![18, -30, 42, 1], ![15, -24, 45, 1], ![36, -24, 44, 2], ![29, -33, 40, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block019_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 19
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block020Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![24, -37, 38, 1], ![28, -16, 48, 2], ![21, -34, 40, 1], ![24, -26, 44, 1],
          ![18, -12, 51, 3], ![25, -34, 40, 1], ![32, -20, 48, 4], ![18, -27, 44, 1],
          ![24, -36, 39, 1], ![26, -44, 34, 2], ![38, -25, 43, 1], ![27, -33, 42, 3],
          ![23, -27, 44, 1], ![22, -25, 45, 1], ![32, -44, 34, 2], ![22, -35, 40, 1],
          ![36, -33, 40, 1], ![20, -6, 52, 2], ![25, -25, 45, 1], ![13, -19, 48, 1],
          ![18, -32, 42, 1], ![21, -32, 42, 1], ![18, -12, 54, 6], ![24, -30, 43, 1],
          ![24, -28, 44, 1], ![40, -40, 40, 8], ![70, -35, 35, 7], ![26, -28, 44, 1],
          ![31, -27, 44, 1], ![30, -39, 39, 3], ![28, -52, 28, 2], ![23, -19, 48, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block020_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 20
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block021Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![41, 41, 82, 41], ![18, -22, 48, 2], ![11, -18, 49, 1], ![14, -18, 49, 1],
          ![26, -38, 39, 1], ![55, 0, 55, 11], ![12, -16, 52, 4], ![26, -22, 47, 1],
          ![72, -36, 36, 9], ![12, -18, 50, 2], ![19, -28, 45, 1], ![20, -32, 43, 1],
          ![28, -40, 38, 1], ![29, -40, 38, 1], ![42, -14, 48, 2], ![24, -36, 42, 3],
          ![14, -22, 48, 1], ![16, -28, 46, 2], ![5, -7, 53, 1], ![28, -42, 37, 1],
          ![48, -34, 39, 1], ![17, 34, 68, 17], ![42, -36, 40, 2], ![38, -32, 42, 1],
          ![24, -38, 40, 1], ![40, -32, 44, 4], ![33, -36, 42, 3], ![24, -22, 48, 1],
          ![23, -35, 42, 1], ![26, -29, 45, 1], ![38, -30, 44, 2], ![38, -40, 38, 1]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block021_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 21
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block022Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![36, -42, 37, 1], ![42, 42, 84, 42], ![39, -40, 38, 1], ![22, -30, 45, 1],
          ![18, -34, 43, 1], ![30, -29, 45, 1], ![24, -28, 48, 4], ![26, -39, 40, 1],
          ![26, -32, 44, 1], ![18, -30, 46, 2], ![27, -30, 45, 1], ![18, -22, 49, 1],
          ![42, -45, 36, 3], ![16, -27, 47, 1], ![22, -34, 44, 2], ![14, -25, 48, 1],
          ![30, -30, 45, 1], ![26, -34, 44, 2], ![23, -22, 49, 1], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block022_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code 22
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Witnesses :
    Fin 23 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block000Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block001Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block002Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block003Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block004Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block005Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block006Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block007Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block008Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block009Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block010Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block011Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block012Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block013Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block014Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block015Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block016Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block017Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block018Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block019Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block020Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block021Witnesses,
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block022Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088_checked :
    ∀ b : Fin 23,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block000_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block001_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block002_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block003_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block004_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block005_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block006_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block007_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block008_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block009_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block010_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block011_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block012_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block013_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block014_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block015_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block016_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block017_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block018_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block019_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block020_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block021_checked
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Block022_checked

/-- The checked finite certificate for representative 088. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative088_checked

/-- Escalation code for representative 089. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Code :
    OneTwoThreeCrossNeighborFourteenUpgradeCode :=
  (2, 4, 3)

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089_tail_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeTailCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 089. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Block000Witnesses :
    Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun r ↦
  (#[![2, 1, 1, 1], ![4, 2, 2, 2], ![5, -2, 2, 1], ![6, 3, 3, 3], ![1, 1, 5, 1],
          ![4, 2, 5, 1], ![8, 4, 4, 4], ![4, -3, 5, 1], ![4, -5, 4, 1], ![10, -4, 4, 2],
          ![5, -6, 4, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] :
        Array OneTwoThreeCrossNeighborFourteenUpgradeWitness).getD
    r.val ![0, 0, 0, 0]

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Block000_checked :
    oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Code 0
        oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 089. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Witnesses :
    Fin 1 → Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness := fun b ↦
  (#[oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Block000Witnesses] :
        Array (Fin 32 → OneTwoThreeCrossNeighborFourteenUpgradeWitness)).getD
    b.val (fun _ ↦ ![0, 0, 0, 0])

theorem oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089_checked :
    ∀ b : Fin 1,
      oneTwoThreeCrossNeighborFourteenUpgradeBlockCheck
          oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Code b.val
          (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Block000_checked

/-- The checked finite certificate for representative 089. -/
def oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089 :
    OneTwoThreeCrossNeighborFourteenUpgradeCertificate
    where
  code := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Code
  valid := by decide +kernel
  tail_checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089_tail_checked
  witnesses := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089Witnesses
  checked := oneTwoThreeCrossNeighborFourteenUpgradeRepresentative089_checked

end Freely290
