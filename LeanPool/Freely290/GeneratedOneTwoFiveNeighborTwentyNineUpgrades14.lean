/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationCore

/-! # Generated one two five neighbor twenty nine upgrades 14

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (9, 7, 15)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -1, -1, 1], 0), (![1, 1, 0, 1], 0), (![1, -3, 0, 1], 0),
          (![-2, -2, -2, 2], 0), (![2, 2, 0, 2], 0), (![3, -3, -4, 1], 0),
          (![0, -9, -6, 1], 0), (![-3, -3, -3, 3], 0), (![2, -4, -6, 1], 0),
          (![0, -3, -6, 1], 0), (![3, 3, 0, 3], 0), (![2, -6, 0, 2], 0),
          (![-4, -4, -4, 4], 0), (![3, -7, -8, 1], 0), (![-1, -15, -8, 1], 0),
          (![3, -13, -9, 1], 0), (![0, -10, -10, 1], 0), (![0, -15, -10, 1], 0),
          (![-1, -17, -8, 1], 0), (![4, 4, 0, 4], 0), (![6, -6, -8, 2], 0),
          (![2, -7, -10, 1], 0), (![5, -17, -10, 1], 0), (![1, -16, -12, 1], 0),
          (![2, -19, -11, 1], 0), (![3, -9, 0, 3], 0), (![3, 7, -4, 1], 0),
          (![0, -18, -12, 2], 0), (![-6, -6, -6, 6], 0), (![1, -21, -12, 1], 0),
          (![-1, -19, -14, 1], 0), (![2, -21, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -18, -14, 1], 0), (![-1, -13, -14, 1], 0), (![3, -13, -14, 1], 0),
          (![4, -8, -12, 2], 0), (![0, -6, -12, 2], 0), (![3, -23, -14, 1], 0),
          (![6, -23, -10, 1], 0), (![-7, -7, -7, 7], 0), (![2, -18, -16, 1], 0),
          (![0, -23, -16, 1], 0), (![5, -19, -16, 1], 0), (![6, 6, 0, 6], 0),
          (![4, -12, 0, 4], 0), (![7, -19, -16, 1], 0), (![9, -9, -12, 3], 0),
          (![3, -26, -16, 1], 0), (![1, -26, -17, 1], 0), (![16, -11, -12, 1], 0),
          (![-1, -25, -18, 1], 0), (![-8, -8, -8, 8], 0), (![6, -14, -16, 2], 0),
          (![-1, -27, -18, 1], 0), (![3, -27, -18, 1], 0), (![-1, -24, -19, 1], 0),
          (![3, -24, -19, 1], 0), (![10, -13, -16, 1], 0), (![7, 7, 0, 7], 0),
          (![-2, -30, -16, 2], 0), (![6, -26, -18, 2], 0), (![0, -27, -18, 3], 0),
          (![2, -27, -20, 1], 0), (![1, -28, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-9, -9, -9, 9], 0), (![5, -27, -20, 1], 0), (![1, -19, -20, 1], 0),
          (![0, -20, -20, 2], 0), (![0, -30, -20, 2], 0), (![13, -29, -14, 1], 0),
          (![0, -17, -20, 1], 0), (![-1, -31, -21, 1], 0), (![3, -31, -21, 1], 0),
          (![5, -11, -18, 1], 0), (![13, -15, -18, 1], 0), (![-2, -34, -16, 2], 0),
          (![8, 8, 0, 8], 0), (![2, -15, -20, 1], 0), (![2, -35, -20, 1], 0),
          (![6, -12, -18, 3], 0), (![-1, -30, -23, 1], 0), (![5, -35, -20, 1], 0),
          (![0, -9, -18, 3], 0), (![12, -12, -16, 4], 0), (![4, -14, -20, 2], 0),
          (![0, -37, -20, 1], 0), (![10, -15, -20, 1], 0), (![-1, -35, -23, 1], 0),
          (![1, -32, -24, 1], 0), (![-1, -33, -24, 1], 0), (![3, -33, -24, 1], 0),
          (![10, -34, -20, 2], 0), (![2, -32, -24, 2], 0), (![6, -27, -24, 1], 0),
          (![-1, -23, -24, 1], 0), (![0, -32, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-11, -11, -11, 11], 0), (![9, 9, 0, 9], 0), (![20, -27, -20, 1], 0),
          (![4, -38, -22, 2], 0), (![6, -18, 0, 6], 0), (![-1, -39, -24, 1], 0),
          (![-1, -31, -26, 1], 0), (![0, -34, -26, 1], 0), (![-1, -36, -26, 1], 0),
          (![2, -29, -26, 1], 0), (![14, -29, -24, 1], 0), (![6, 14, -8, 2], 0),
          (![0, -36, -24, 4], 0), (![5, -41, -18, 1], 0), (![2, -39, -26, 1], 0),
          (![4, -26, -26, 1], 0), (![16, -32, -24, 1], 0), (![5, -39, -26, 1], 0),
          (![-1, -41, -26, 1], 0), (![-12, -12, -12, 12], 0), (![2, -42, -24, 2], 0),
          (![2, -23, -26, 1], 0), (![9, -21, -24, 3], 0), (![0, -36, -28, 1], 0),
          (![16, -34, -25, 1], 0), (![0, -31, -28, 1], 0), (![-1, -21, -26, 1], 0),
          (![-2, -38, -28, 2], 0), (![4, -42, -26, 2], 0), (![0, -41, -28, 1], 0),
          (![7, -31, -28, 1], 0), (![-1, -42, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -39, -29, 1], 0), (![6, -45, -24, 1], 0), (![4, -27, -28, 1], 0),
          (![8, -36, -28, 2], 0), (![-2, -26, -28, 2], 0), (![-3, -45, -24, 3], 0),
          (![4, -13, -24, 1], 0), (![-13, -13, -13, 13], 0), (![9, -39, -27, 3], 0),
          (![7, -21, 0, 7], 0), (![14, -37, -28, 1], 0), (![6, -26, -28, 2], 0),
          (![8, -16, -24, 4], 0), (![6, -39, -30, 1], 0), (![7, -35, -30, 1], 0),
          (![5, -42, -30, 1], 0), (![0, -30, -30, 1], 0), (![11, 11, 0, 11], 0),
          (![2, -45, -30, 1], 0), (![0, -12, -24, 4], 0), (![6, -46, -28, 2], 0),
          (![5, -45, -30, 1], 0), (![12, -37, -30, 1], 0), (![0, -30, -30, 3], 0),
          (![4, -48, -29, 1], 0), (![0, -27, -30, 1], 0), (![0, -45, -30, 3], 0),
          (![12, -46, -20, 2], 0), (![-14, -14, -14, 14], 0), (![7, -47, -30, 1], 0),
          (![1, -49, -30, 1], 0), (![10, -43, -31, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -48, -31, 1], 0), (![2, -25, -30, 1], 0), (![6, -49, -30, 1], 0),
          (![4, -36, -32, 2], 0), (![0, -46, -32, 2], 0), (![22, -31, -28, 1], 0),
          (![7, -51, -28, 1], 0), (![-1, -45, -33, 1], 0), (![0, -46, -33, 1], 0),
          (![-3, -51, -24, 3], 0), (![10, -25, -30, 1], 0), (![10, -38, -32, 2], 0),
          (![12, 12, 0, 12], 0), (![6, -23, -30, 1], 0), (![-1, -43, -34, 1], 0),
          (![-1, -44, -34, 1], 0), (![3, -44, -34, 1], 0), (![4, -43, -34, 1], 0),
          (![1, -47, -34, 1], 0), (![8, -24, 0, 8], 0), (![14, -38, -32, 2], 0),
          (![11, -23, -30, 1], 0), (![6, -47, -34, 1], 0), (![12, -46, -33, 1], 0),
          (![1, -50, -34, 1], 0), (![9, -39, -34, 1], 0), (![0, -55, -30, 1], 0),
          (![18, -18, -24, 6], 0), (![6, -52, -32, 2], 0), (![8, -49, -34, 1], 0),
          (![6, -21, -30, 3], 0), (![7, -45, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -50, -35, 1], 0), (![-1, -53, -34, 1], 0), (![3, -53, -34, 1], 0),
          (![2, -52, -34, 2], 0), (![32, -22, -24, 2], 0), (![2, -43, -36, 1], 0),
          (![0, -49, -36, 1], 0), (![5, -44, -36, 1], 0), (![5, -48, -36, 1], 0),
          (![0, -39, -36, 1], 0), (![13, 13, 0, 13], 0), (![-2, -50, -36, 2], 0),
          (![-16, -16, -16, 16], 0), (![15, -51, -30, 3], 0), (![0, -53, -36, 1], 0),
          (![1, -46, -37, 1], 0), (![3, -48, -36, 3], 0), (![8, -51, -36, 1], 0),
          (![9, -51, -36, 1], 0), (![12, -28, -32, 4], 0), (![-2, -54, -36, 2], 0),
          (![12, -49, -36, 1], 0), (![13, -41, -36, 1], 0), (![6, -51, -37, 1], 0),
          (![9, -36, -36, 1], 0), (![10, -53, -36, 1], 0), (![-1, -45, -38, 1], 0),
          (![6, -54, -36, 2], 0), (![-2, -48, -38, 2], 0), (![2, -51, -38, 1], 0),
          (![15, -39, -36, 1], 0), (![6, -57, -33, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -42, -38, 1], 0), (![2, -41, -38, 1], 0), (![9, -27, 0, 9], 0),
          (![6, -48, -38, 2], 0), (![20, -26, -32, 2], 0), (![3, -55, -38, 1], 0),
          (![10, -51, -38, 1], 0), (![-17, -17, -17, 17], 0), (![-1, -53, -39, 1], 0),
          (![-1, -57, -38, 1], 0), (![-1, -37, -38, 1], 0), (![14, 14, 0, 14], 0),
          (![-4, -60, -32, 4], 0), (![4, -37, -38, 1], 0), (![12, -41, -38, 1], 0),
          (![2, -36, -38, 1], 0), (![6, -55, -39, 1], 0), (![9, 21, -12, 3], 0),
          (![0, -47, -40, 1], 0), (![12, -52, -36, 4], 0), (![0, -54, -36, 6], 0),
          (![0, -45, -40, 1], 0), (![2, -55, -40, 1], 0), (![1, -44, -40, 1], 0),
          (![6, -54, -40, 1], 0), (![1, -43, -40, 1], 0), (![2, -57, -40, 1], 0),
          (![4, -54, -40, 2], 0), (![2, -56, -40, 2], 0), (![5, -57, -40, 1], 0),
          (![21, -21, -28, 7], 0), (![0, -54, -41, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -40, -40, 1], 0), (![12, -47, -40, 1], 0), (![10, -61, -38, 1], 0),
          (![-18, -18, -18, 18], 0), (![10, -54, -40, 2], 0), (![11, -43, -40, 1], 0),
          (![3, -63, -36, 3], 0), (![15, -50, -40, 1], 0), (![2, -59, -41, 1], 0),
          (![18, -37, -38, 1], 0), (![1, -51, -42, 1], 0), (![2, -38, -40, 2], 0),
          (![0, -40, -40, 4], 0), (![9, -5, -28, 1], 0), (![6, -51, -42, 1], 0),
          (![3, -61, -41, 1], 0), (![1, -46, -42, 1], 0), (![7, -37, -40, 1], 0),
          (![12, -31, -38, 1], 0), (![0, -60, -40, 4], 0), (![26, -58, -28, 2], 0),
          (![-3, -57, -42, 3], 0), (![1, -61, -42, 1], 0), (![-1, -55, -43, 1], 0),
          (![6, -63, -39, 3], 0), (![23, -57, -38, 1], 0), (![6, -61, -42, 1], 0),
          (![0, -34, -40, 2], 0), (![-2, -62, -42, 2], 0), (![3, -27, -38, 1], 0),
          (![1, -41, -42, 1], 0), (![3, -60, -43, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-19, -19, -19, 19], 0), (![0, -67, -40, 1], 0), (![6, -41, -42, 1], 0),
          (![6, -62, -42, 2], 0), (![10, -22, -36, 2], 0), (![1, -57, -44, 1], 0),
          (![-1, -59, -44, 1], 0), (![12, -54, -42, 3], 0), (![1, -60, -44, 1], 0),
          (![-1, -49, -44, 1], 0), (![-3, -39, -42, 3], 0), (![26, -30, -36, 2], 0),
          (![-4, -68, -32, 4], 0), (![9, -53, -44, 1], 0), (![-1, -63, -44, 1], 0),
          (![5, -68, -41, 1], 0), (![6, -62, -44, 1], 0), (![4, -63, -44, 1], 0),
          (![21, -51, -42, 1], 0), (![16, 16, 0, 16], 0), (![4, -30, -40, 2], 0),
          (![1, -65, -44, 1], 0), (![16, -41, -42, 1], 0), (![0, -62, -45, 1], 0),
          (![4, -44, -44, 1], 0), (![9, -39, -42, 3], 0), (![6, -29, -40, 1], 0),
          (![4, -70, -40, 2], 0), (![12, -24, -36, 6], 0), (![16, -57, -44, 1], 0),
          (![21, -61, -42, 1], 0), (![-1, -56, -46, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -54, -46, 1], 0), (![-1, -61, -46, 1], 0), (![2, -53, -46, 1], 0),
          (![-2, -60, -46, 2], 0), (![10, -70, -40, 2], 0), (![-1, -51, -46, 1], 0),
          (![3, -51, -46, 1], 0), (![2, -64, -46, 1], 0), (![1, -68, -45, 1], 0),
          (![30, -57, -40, 1], 0), (![2, -49, -46, 1], 0), (![0, -18, -36, 6], 0),
          (![24, -24, -32, 8], 0), (![0, -63, -42, 7], 0), (![9, -69, -42, 3], 0),
          (![12, -54, -46, 1], 0), (![10, -64, -46, 1], 0), (![33, -35, -38, 1], 0),
          (![11, -33, 0, 11], 0), (![8, -28, -40, 4], 0), (![0, -74, -40, 2], 0),
          (![0, -69, -46, 1], 0), (![1, -37, -44, 1], 0), (![7, -68, -46, 1], 0),
          (![11, -69, -45, 1], 0), (![-1, -73, -44, 1], 0), (![17, 17, 0, 17], 0),
          (![20, -30, -40, 2], 0), (![-2, -70, -46, 2], 0), (![18, -69, -30, 3], 0),
          (![-1, -55, -48, 1], 0), (![12, -70, -45, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block011Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-21, -21, -21, 21], 0), (![3, -65, -48, 1], 0), (![5, -43, -46, 1], 0),
          (![2, -64, -48, 2], 0), (![-2, -66, -48, 2], 0), (![3, -67, -48, 1], 0),
          (![8, -65, -48, 1], 0), (![4, -52, -48, 1], 0), (![12, -72, -45, 1], 0),
          (![-1, -41, -46, 1], 0), (![5, -51, -48, 1], 0), (![6, -66, -48, 2], 0),
          (![20, -68, -40, 4], 0), (![7, -51, -48, 1], 0), (![20, -49, -46, 1], 0),
          (![6, -54, -48, 3], 0), (![6, -65, -49, 1], 0), (![15, -61, -48, 1], 0),
          (![0, -69, -48, 3], 0), (![4, -64, -48, 4], 0), (![12, -54, -48, 2], 0),
          (![-1, -47, -48, 1], 0), (![3, -47, -48, 1], 0), (![1, -70, -49, 1], 0),
          (![0, -62, -50, 1], 0), (![1, -63, -50, 1], 0), (![1, -59, -50, 1], 0),
          (![-2, -46, -48, 2], 0), (![0, -64, -50, 2], 0), (![0, -57, -50, 1], 0),
          (![6, -59, -50, 1], 0), (![7, -60, -50, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block011_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 11
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block012Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -73, -49, 1], 0), (![15, -57, -48, 3], 0), (![7, -57, -50, 1], 0),
          (![-22, -22, -22, 22], 0), (![18, 18, 0, 18], 0), (![11, -63, -50, 1], 0),
          (![1, -53, -50, 1], 0), (![12, -62, -50, 1], 0), (![-1, -66, -51, 1], 0),
          (![9, -75, -48, 1], 0), (![6, -53, -50, 1], 0), (![40, -54, -40, 2], 0),
          (![8, -76, -44, 4], 0), (![4, -77, -48, 1], 0), (![13, -45, -48, 1], 0),
          (![1, -74, -50, 1], 0), (![-1, -71, -51, 1], 0), (![16, -63, -50, 1], 0),
          (![0, -75, -50, 1], 0), (![12, -36, 0, 12], 0), (![-2, -78, -48, 2], 0),
          (![1, -49, -50, 1], 0), (![21, -57, -48, 3], 0), (![2, -73, -51, 1], 0),
          (![24, -52, -48, 1], 0), (![6, -49, -50, 1], 0), (![3, -81, -46, 1], 0),
          (![-2, -62, -52, 2], 0), (![0, -68, -52, 2], 0), (![10, -75, -50, 1], 0),
          (![2, -47, -50, 1], 0), (![7, -74, -51, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block012_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 12
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block013Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -76, -51, 1], 0), (![5, -47, -50, 1], 0), (![21, -59, -50, 1], 0),
          (![-2, -72, -52, 2], 0), (![4, -58, -52, 2], 0), (![27, -27, -36, 9], 0),
          (![5, -81, -48, 1], 0), (![-23, -23, -23, 23], 0), (![9, -78, -48, 3], 0),
          (![2, -45, -50, 1], 0), (![30, -61, -48, 1], 0), (![28, -58, -48, 2], 0),
          (![12, 28, -16, 4], 0), (![16, -49, -50, 1], 0), (![21, -53, -50, 1], 0),
          (![14, -28, -42, 7], 0), (![7, -71, -53, 1], 0), (![19, 19, 0, 19], 0),
          (![10, -45, -50, 1], 0), (![0, -72, -48, 8], 0), (![10, -82, -36, 2], 0),
          (![25, -57, -50, 1], 0), (![12, -45, -50, 1], 0), (![3, -78, -51, 3], 0),
          (![-1, -64, -54, 1], 0), (![3, -69, -54, 1], 0), (![48, -33, -36, 3], 0),
          (![4, -78, -52, 2], 0), (![8, -52, -52, 2], 0), (![21, -49, -50, 1], 0),
          (![4, -73, -54, 1], 0), (![6, -72, -54, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block013_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 13
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block014Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -74, -54, 1], 0), (![1, -75, -54, 1], 0), (![0, -21, -42, 7], 0),
          (![32, -64, -48, 2], 0), (![10, -78, -52, 2], 0), (![6, -75, -54, 1], 0),
          (![1, -77, -54, 1], 0), (![4, -58, -54, 1], 0), (![2, -70, -55, 1], 0),
          (![-3, -75, -54, 3], 0), (![6, -77, -54, 1], 0), (![-2, -82, -52, 2], 0),
          (![-24, -24, -24, 24], 0), (![-1, -79, -54, 1], 0), (![3, -79, -54, 1], 0),
          (![2, -75, -55, 1], 0), (![6, -74, -55, 1], 0), (![7, -85, -50, 1], 0),
          (![11, -77, -54, 1], 0), (![4, -84, -48, 4], 0), (![4, -46, -52, 2], 0),
          (![14, -59, -54, 1], 0), (![32, -57, -50, 1], 0), (![11, -73, -55, 1], 0),
          (![0, -68, -56, 1], 0), (![13, -39, 0, 13], 0), (![2, -73, -56, 1], 0),
          (![18, -42, -48, 6], 0), (![0, -72, -56, 2], 0), (![5, -73, -56, 1], 0),
          (![-3, -81, -54, 3], 0), (![15, -72, -55, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block014_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 14
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block015Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -76, -56, 1], 0), (![9, -71, -56, 1], 0), (![5, -63, -56, 1], 0),
          (![32, -68, -50, 2], 0), (![0, -62, -56, 2], 0), (![7, -63, -56, 1], 0),
          (![2, -79, -56, 1], 0), (![9, -76, -56, 1], 0), (![7, -78, -56, 1], 0),
          (![5, -79, -56, 1], 0), (![0, -59, -56, 1], 0), (![-2, -42, -52, 2], 0),
          (![-4, -76, -56, 4], 0), (![9, -81, -54, 3], 0), (![4, -81, -56, 1], 0),
          (![2, -58, -56, 1], 0), (![-3, -72, -57, 3], 0), (![23, -85, -48, 1], 0),
          (![5, -35, -50, 1], 0), (![8, -84, -52, 4], 0), (![0, -82, -56, 2], 0),
          (![2, -83, -56, 1], 0), (![18, -71, -56, 1], 0), (![14, -84, -54, 1], 0),
          (![0, -84, -56, 1], 0), (![12, -59, -56, 1], 0), (![0, -71, -58, 1], 0),
          (![14, -62, -56, 2], 0), (![-2, -84, -56, 2], 0), (![3, -75, -58, 1], 0),
          (![-1, -67, -58, 1], 0), (![9, -72, -57, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block015_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 15
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block016Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -66, -58, 1], 0), (![4, -67, -58, 1], 0), (![30, -39, -48, 3], 0),
          (![-2, -78, -58, 2], 0), (![12, -90, -48, 2], 0), (![4, -65, -58, 1], 0),
          (![0, -81, -58, 1], 0), (![10, -76, -58, 1], 0), (![6, -88, -55, 1], 0),
          (![12, -71, -58, 1], 0), (![7, -53, -56, 1], 0), (![8, -54, -56, 2], 0),
          (![16, -72, -56, 4], 0), (![15, -91, -48, 1], 0), (![0, -61, -58, 1], 0),
          (![-1, -78, -59, 1], 0), (![-1, -79, -59, 1], 0), (![21, 21, 0, 21], 0),
          (![4, -51, -56, 1], 0), (![-4, -52, -56, 4], 0), (![-6, -90, -48, 6], 0),
          (![12, -81, -58, 1], 0), (![4, -85, -58, 1], 0), (![6, -80, -59, 1], 0),
          (![11, -75, -59, 1], 0), (![10, -61, -58, 1], 0), (![15, -53, -56, 1], 0),
          (![8, -26, -48, 2], 0), (![-26, -26, -26, 26], 0), (![-1, -87, -58, 1], 0),
          (![0, -77, -60, 1], 0), (![0, -72, -60, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block016_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 16
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block017Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![18, -86, -56, 1], 0), (![1, -79, -60, 1], 0), (![6, -73, -60, 1], 0),
          (![18, -78, -54, 6], 0), (![14, -42, 0, 14], 0), (![6, -79, -60, 1], 0),
          (![0, -81, -54, 9], 0), (![2, -82, -60, 1], 0), (![22, -76, -58, 1], 0),
          (![1, -83, -60, 1], 0), (![5, -67, -60, 1], 0), (![28, -74, -56, 2], 0),
          (![12, -52, -56, 4], 0), (![0, -65, -60, 1], 0), (![0, -85, -60, 1], 0),
          (![3, -88, -59, 1], 0), (![0, -78, -61, 1], 0), (![8, -55, -58, 1], 0),
          (![7, -65, -60, 1], 0), (![16, -32, -48, 8], 0), (![12, -78, -60, 2], 0),
          (![6, -81, -60, 3], 0), (![2, -87, -60, 1], 0), (![7, -79, -61, 1], 0),
          (![3, -84, -60, 3], 0), (![5, -87, -60, 1], 0), (![13, -55, -58, 1], 0),
          (![14, -70, -60, 2], 0), (![10, -84, -60, 2], 0), (![12, -85, -60, 1], 0),
          (![1, -89, -60, 1], 0), (![12, -78, -61, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block017_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 17
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block018Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![13, -76, -61, 1], 0), (![16, -83, -60, 1], 0), (![6, -89, -60, 1], 0),
          (![0, -60, -60, 2], 0), (![22, 22, 0, 22], 0), (![1, -81, -62, 1], 0),
          (![21, -73, -60, 1], 0), (![-27, -27, -27, 27], 0), (![9, -86, -61, 1], 0),
          (![1, -71, -62, 1], 0), (![15, -81, -60, 3], 0), (![4, -90, -60, 2], 0),
          (![0, -24, -48, 8], 0), (![6, -71, -62, 1], 0), (![3, -95, -58, 1], 0),
          (![1, -86, -62, 1], 0), (![7, -89, -61, 1], 0), (![11, -81, -62, 1], 0),
          (![54, -57, -48, 1], 0), (![12, -92, -56, 4], 0), (![10, -90, -60, 2], 0),
          (![11, -71, -62, 1], 0), (![16, -89, -60, 1], 0), (![-1, -82, -63, 1], 0),
          (![3, -82, -63, 1], 0), (![3, -57, -60, 3], 0), (![10, -57, -60, 1], 0),
          (![24, -74, -60, 2], 0), (![0, -60, -60, 6], 0), (![16, -81, -62, 1], 0),
          (![12, -57, -60, 1], 0), (![2, -86, -63, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block018_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 18
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block019Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -87, -63, 1], 0), (![1, -91, -62, 1], 0), (![5, -95, -60, 1], 0),
          (![8, -96, -58, 2], 0), (![0, -54, -60, 2], 0), (![6, -91, -62, 1], 0),
          (![10, -55, -60, 1], 0), (![16, -86, -62, 1], 0), (![-1, -78, -64, 1], 0),
          (![9, -47, -58, 1], 0), (![4, -79, -64, 1], 0), (![0, -90, -60, 6], 0),
          (![24, -92, -40, 4], 0), (![1, -85, -64, 1], 0), (![39, -87, -42, 3], 0),
          (![3, -74, -64, 1], 0), (![0, -52, -60, 1], 0), (![1, -87, -64, 1], 0),
          (![9, -83, -64, 1], 0), (![-28, -28, -28, 28], 0), (![14, -94, -60, 2], 0),
          (![33, -33, -44, 11], 0), (![8, -73, -64, 1], 0), (![19, -80, -63, 1], 0),
          (![10, -91, -63, 1], 0), (![11, -85, -64, 1], 0), (![23, 23, 0, 23], 0),
          (![2, -98, -60, 2], 0), (![20, -86, -62, 2], 0), (![0, -51, -60, 3], 0),
          (![9, -89, -64, 1], 0), (![2, -85, -65, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block019_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 19
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block020Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-3, -93, -63, 3], 0), (![26, -81, -62, 1], 0), (![1, -67, -64, 1], 0),
          (![4, -96, -62, 2], 0), (![4, -50, -60, 2], 0), (![16, -85, -64, 1], 0),
          (![21, -49, -56, 7], 0), (![7, -87, -65, 1], 0), (![0, -90, -65, 1], 0),
          (![14, -89, -64, 1], 0), (![17, -39, -56, 1], 0), (![12, -98, -60, 2], 0),
          (![8, -72, -64, 4], 0), (![9, -93, -64, 1], 0), (![11, -67, -64, 1], 0),
          (![9, -93, -63, 3], 0), (![2, -84, -66, 1], 0), (![0, -79, -66, 1], 0),
          (![15, -33, -54, 3], 0), (![0, -92, -64, 4], 0), (![44, -62, -56, 2], 0),
          (![7, -83, -66, 1], 0), (![0, -89, -66, 1], 0), (![3, -76, -66, 1], 0),
          (![8, -86, -66, 1], 0), (![18, -69, -64, 1], 0), (![16, -67, -64, 1], 0),
          (![14, -102, -56, 2], 0), (![-2, -90, -66, 2], 0), (![0, -73, -66, 1], 0),
          (![7, -47, -60, 1], 0), (![10, -88, -66, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block020_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 20
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block021Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-29, -29, -29, 29], 0), (![39, -45, -54, 3], 0), (![2, -93, -66, 1], 0),
          (![0, -92, -66, 2], 0), (![-6, -102, -48, 6], 0), (![3, -71, -66, 1], 0),
          (![15, -79, -66, 1], 0), (![1, -60, -64, 1], 0), (![6, -86, -67, 1], 0),
          (![26, -85, -64, 1], 0), (![8, -71, -66, 1], 0), (![20, -50, -60, 2], 0),
          (![20, -76, -64, 4], 0), (![-1, -59, -64, 1], 0), (![5, -69, -66, 1], 0),
          (![3, -96, -66, 1], 0), (![6, -91, -67, 1], 0), (![7, -69, -66, 1], 0),
          (![15, -73, -66, 1], 0), (![24, 24, 0, 24], 0), (![12, -46, -60, 2], 0),
          (![28, -73, -64, 1], 0), (![6, -45, -60, 3], 0), (![0, -98, -66, 1], 0),
          (![-1, -82, -68, 1], 0), (![3, -85, -68, 1], 0), (![2, -81, -68, 1], 0),
          (![-2, -86, -68, 2], 0), (![-2, -88, -68, 2], 0), (![5, -81, -68, 1], 0),
          (![2, -91, -68, 1], 0), (![20, -74, -66, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block021_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 21
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block022Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -96, -67, 1], 0), (![-1, -77, -68, 1], 0), (![3, -77, -68, 1], 0),
          (![6, -88, -68, 2], 0), (![8, -86, -68, 2], 0), (![6, -105, -60, 3], 0),
          (![-1, -75, -68, 1], 0), (![5, -76, -68, 1], 0), (![18, -36, -54, 9], 0),
          (![4, -75, -68, 1], 0), (![4, -95, -68, 1], 0), (![2, -94, -68, 2], 0),
          (![16, -48, 0, 16], 0), (![34, -79, -64, 1], 0), (![8, -101, -66, 1], 0),
          (![1, -90, -69, 1], 0), (![6, -87, -69, 1], 0), (![3, -97, -68, 1], 0),
          (![6, -105, -64, 1], 0), (![28, -76, -64, 4], 0), (![22, -46, -60, 2], 0),
          (![-7, -105, -56, 7], 0), (![2, -71, -68, 1], 0), (![-3, -90, -69, 3], 0),
          (![4, -94, -69, 1], 0), (![5, -71, -68, 1], 0), (![15, -105, -60, 3], 0),
          (![12, -94, -68, 2], 0), (![24, -92, -66, 2], 0), (![4, -53, -64, 1], 0),
          (![20, -81, -68, 1], 0), (![9, -94, -69, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block022_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 22
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block023Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![14, -89, -69, 1], 0), (![0, -87, -70, 1], 0), (![2, -85, -70, 1], 0),
          (![2, -100, -68, 2], 0), (![18, -78, -68, 2], 0), (![5, -85, -70, 1], 0),
          (![1, -93, -70, 1], 0), (![6, -84, -70, 1], 0), (![21, -91, -63, 7], 0),
          (![0, -27, -54, 9], 0), (![0, -95, -70, 1], 0), (![0, -110, -60, 2], 0),
          (![36, -36, -48, 12], 0), (![39, -83, -64, 1], 0), (![33, -81, -66, 1], 0),
          (![1, -78, -70, 1], 0), (![12, -90, -70, 1], 0), (![2, -97, -70, 1], 0),
          (![2, -77, -70, 1], 0), (![12, -104, -64, 4], 0), (![16, -98, -68, 2], 0),
          (![5, -77, -70, 1], 0), (![15, -87, -70, 1], 0), (![-1, -91, -71, 1], 0),
          (![3, -91, -71, 1], 0), (![0, -75, -70, 1], 0), (![10, -97, -70, 1], 0),
          (![12, -42, -60, 6], 0), (![14, -90, -70, 2], 0), (![17, -85, -70, 1], 0),
          (![0, -111, -60, 3], 0), (![-1, -96, -71, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block023_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 23
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block024Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-31, -31, -31, 31], 0), (![17, -59, -66, 1], 0), (![29, -87, -68, 1], 0),
          (![4, -100, -70, 2], 0), (![-2, -106, -68, 2], 0), (![5, -109, -66, 1], 0),
          (![20, -85, -70, 1], 0), (![2, -72, -70, 1], 0), (![2, -99, -71, 1], 0),
          (![1, -103, -70, 1], 0), (![20, -59, -66, 1], 0), (![6, -106, -68, 2], 0),
          (![4, -104, -68, 4], 0), (![30, -45, -60, 3], 0), (![15, -75, -70, 1], 0),
          (![-1, -101, -71, 1], 0), (![-3, -105, -69, 3], 0), (![29, -75, -68, 1], 0),
          (![2, -61, -68, 1], 0), (![64, -44, -48, 4], 0), (![4, -86, -72, 2], 0),
          (![11, -103, -70, 1], 0), (![1, -69, -70, 1], 0), (![21, -78, -70, 1], 0),
          (![2, -103, -71, 1], 0), (![7, -105, -70, 1], 0), (![6, -69, -70, 1], 0),
          (![0, -98, -72, 2], 0), (![10, -88, -72, 2], 0), (![34, -87, -68, 1], 0),
          (![39, -91, -66, 1], 0), (![3, -96, -72, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block024_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 24
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block025Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -96, -71, 1], 0), (![16, -103, -70, 1], 0), (![-3, -99, -72, 3], 0),
          (![10, -96, -72, 2], 0), (![0, -78, -72, 2], 0), (![7, -107, -70, 1], 0),
          (![2, -111, -68, 1], 0), (![-1, -97, -73, 1], 0), (![3, -97, -73, 1], 0),
          (![17, -51, 0, 17], 0), (![36, -27, -54, 1], 0), (![26, 26, 0, 26], 0),
          (![-4, -100, -72, 4], 0), (![1, -109, -70, 1], 0), (![16, -69, -70, 1], 0),
          (![23, -96, -71, 1], 0), (![4, -100, -73, 1], 0), (![9, -99, -72, 3], 0),
          (![27, -77, -70, 1], 0), (![-32, -32, -32, 32], 0), (![30, -102, -60, 6], 0),
          (![15, -107, -70, 1], 0), (![0, -99, -66, 11], 0), (![0, -70, -70, 7], 0),
          (![1, -90, -74, 1], 0), (![-1, -89, -74, 1], 0), (![3, -89, -74, 1], 0),
          (![0, -106, -72, 2], 0), (![2, -92, -74, 2], 0), (![6, -95, -74, 1], 0),
          (![-1, -99, -74, 1], 0), (![4, -98, -74, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block025_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 25
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block026Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -94, -74, 1], 0), (![4, -99, -74, 1], 0), (![27, -109, -66, 1], 0),
          (![6, -96, -72, 6], 0), (![16, -102, -72, 2], 0), (![-1, -83, -74, 1], 0),
          (![18, -81, -72, 3], 0), (![1, -102, -74, 1], 0), (![1, -82, -74, 1], 0),
          (![33, -67, -68, 1], 0), (![0, -105, -70, 7], 0), (![18, -102, -72, 2], 0),
          (![24, -56, -64, 8], 0), (![19, -51, -66, 1], 0), (![22, -67, -70, 1], 0),
          (![2, -95, -75, 1], 0), (![2, -97, -75, 1], 0), (![8, -103, -74, 1], 0),
          (![9, -103, -74, 1], 0), (![-4, -108, -72, 4], 0), (![24, -98, -72, 2], 0),
          (![-3, -69, -72, 3], 0), (![36, -93, -70, 1], 0), (![6, -99, -75, 1], 0),
          (![0, -96, -75, 3], 0), (![19, -93, -74, 1], 0), (![1, -107, -74, 1], 0),
          (![26, -82, -72, 2], 0), (![12, -102, -74, 2], 0), (![1, -77, -74, 1], 0),
          (![6, -107, -74, 1], 0), (![7, -102, -75, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block026_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 26
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block027Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -103, -75, 1], 0), (![6, -77, -74, 1], 0), (![30, -105, -70, 1], 0),
          (![18, -72, -72, 2], 0), (![20, -106, -72, 2], 0), (![0, -93, -76, 1], 0),
          (![-1, -91, -76, 1], 0), (![-33, -33, -33, 33], 0), (![7, -105, -75, 1], 0),
          (![4, -91, -76, 1], 0), (![27, 27, 0, 27], 0), (![-2, -90, -76, 2], 0),
          (![12, -108, -72, 4], 0), (![4, -101, -76, 1], 0), (![39, -39, -52, 13], 0),
          (![5, -88, -76, 1], 0), (![-1, -86, -76, 1], 0), (![27, -65, -70, 1], 0),
          (![5, -103, -76, 1], 0), (![-4, -96, -76, 4], 0), (![4, -102, -76, 2], 0),
          (![7, -103, -76, 1], 0), (![5, -57, -70, 1], 0), (![0, -84, -76, 1], 0),
          (![-1, -106, -76, 1], 0), (![60, -81, -60, 3], 0), (![0, -83, -76, 1], 0),
          (![30, -78, -72, 2], 0), (![12, -114, -66, 6], 0), (![15, -99, -76, 1], 0),
          (![4, -113, -74, 1], 0), (![7, -110, -75, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block027_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 27
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block028Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -108, -76, 1], 0), (![20, -115, -70, 1], 0), (![-1, -81, -76, 1], 0),
          (![8, -84, -76, 2], 0), (![4, -82, -76, 2], 0), (![0, -109, -76, 1], 0),
          (![6, -119, -70, 1], 0), (![17, -88, -76, 1], 0), (![5, -116, -73, 1], 0),
          (![12, -83, -76, 1], 0), (![7, -109, -76, 1], 0), (![18, -54, 0, 18], 0),
          (![12, -96, -76, 4], 0), (![2, -79, -76, 1], 0), (![-3, -117, -72, 3], 0),
          (![12, -108, -76, 1], 0), (![20, -88, -76, 1], 0), (![4, -111, -76, 1], 0),
          (![-1, -97, -78, 1], 0), (![40, -52, -64, 4], 0), (![6, -110, -76, 2], 0),
          (![0, -101, -78, 1], 0), (![10, -79, -76, 1], 0), (![-1, -92, -78, 1], 0),
          (![3, -92, -78, 1], 0), (![-7, -119, -56, 7], 0), (![7, -101, -78, 1], 0),
          (![20, -102, -76, 2], 0), (![-34, -34, -34, 34], 0), (![-3, -93, -78, 3], 0),
          (![4, -105, -78, 1], 0), (![0, -106, -78, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block028_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 28
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block029Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -102, -78, 3], 0), (![18, -81, -76, 1], 0), (![16, -115, -74, 1], 0),
          (![-2, -106, -78, 2], 0), (![-2, -114, -76, 2], 0), (![3, -87, -78, 1], 0),
          (![14, -95, -78, 1], 0), (![0, -86, -78, 1], 0), (![15, -96, -78, 1], 0),
          (![8, -107, -78, 1], 0), (![-1, -85, -78, 1], 0), (![-2, -74, -76, 2], 0),
          (![28, 28, 0, 28], 0), (![4, -85, -78, 1], 0), (![15, -91, -78, 1], 0),
          (![-3, -108, -78, 3], 0), (![3, -104, -79, 1], 0), (![0, -111, -78, 1], 0),
          (![6, -87, -78, 3], 0), (![-8, -120, -64, 8], 0), (![8, -74, -76, 2], 0),
          (![14, -107, -78, 1], 0), (![7, -111, -78, 1], 0), (![11, -100, -79, 1], 0),
          (![-1, -108, -79, 1], 0), (![30, -89, -76, 1], 0), (![18, -105, -78, 1], 0),
          (![24, -82, -76, 2], 0), (![4, -72, -76, 2], 0), (![0, -81, -78, 1], 0),
          (![-1, -71, -76, 1], 0), (![8, -82, -78, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block029_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 29
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block030Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![14, -103, -79, 1], 0), (![42, -87, -72, 3], 0), (![1, -99, -80, 1], 0),
          (![12, -110, -78, 2], 0), (![18, 42, -24, 6], 0), (![-1, -115, -78, 1], 0),
          (![0, -105, -80, 1], 0), (![6, -98, -80, 1], 0), (![7, -102, -80, 1], 0),
          (![5, -95, -80, 1], 0), (![0, -107, -80, 1], 0), (![0, -94, -80, 2], 0),
          (![24, -104, -72, 8], 0), (![25, -101, -78, 1], 0), (![11, -99, -80, 1], 0),
          (![5, -92, -80, 1], 0), (![12, -100, -80, 1], 0), (![10, -105, -80, 1], 0),
          (![3, -117, -78, 1], 0), (![0, -108, -72, 12], 0), (![0, -90, -80, 2], 0),
          (![1, -89, -80, 1], 0), (![15, -123, -54, 3], 0), (![7, -90, -80, 1], 0),
          (![1, -88, -80, 1], 0), (![6, -89, -80, 1], 0), (![16, -99, -80, 1], 0),
          (![4, -110, -80, 2], 0), (![2, -88, -80, 2], 0), (![2, -87, -80, 1], 0),
          (![1, -113, -80, 1], 0), (![5, -104, -81, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block030_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 30
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block031Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -106, -81, 1], 0), (![11, -89, -80, 1], 0), (![6, -113, -80, 1], 0),
          (![12, -108, -80, 2], 0), (![2, -86, -80, 2], 0), (![6, -117, -78, 3], 0),
          (![10, -87, -80, 1], 0), (![9, -106, -81, 1], 0), (![12, -78, -78, 3], 0),
          (![8, -75, -78, 1], 0), (![5, -115, -80, 1], 0), (![4, -114, -80, 2], 0),
          (![8, -108, -80, 4], 0), (![7, -115, -80, 1], 0), (![32, -101, -78, 1], 0),
          (![10, -109, -81, 1], 0), (![12, -108, -81, 1], 0), (![29, 29, 0, 29], 0),
          (![19, -57, 0, 19], 0), (![4, -112, -80, 4], 0), (![10, -114, -80, 2], 0),
          (![5, -117, -80, 1], 0), (![16, -113, -80, 1], 0), (![48, -96, -72, 3], 0),
          (![5, -114, -81, 1], 0), (![24, -115, -78, 1], 0), (![15, -117, -78, 3], 0),
          (![42, -42, -56, 14], 0), (![0, -108, -82, 2], 0), (![15, -115, -80, 1], 0),
          (![25, -105, -80, 1], 0), (![10, -82, -80, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block031_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 31
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block032Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -116, -81, 1], 0), (![20, -87, -80, 1], 0), (![17, -115, -80, 1], 0),
          (![0, -80, -80, 2], 0), (![24, -94, -80, 2], 0), (![24, -117, -78, 1], 0),
          (![21, -113, -80, 1], 0), (![9, -116, -81, 1], 0), (![0, -118, -81, 1], 0),
          (![-3, -123, -78, 3], 0), (![28, -115, -78, 1], 0), (![20, -122, -76, 2], 0),
          (![-36, -36, -36, 36], 0), (![17, -117, -80, 1], 0), (![14, -49, -70, 7], 0),
          (![3, -107, -83, 1], 0), (![17, -114, -81, 1], 0), (![22, -85, -80, 1], 0),
          (![30, -97, -80, 1], 0), (![20, -108, -80, 4], 0), (![22, -86, -80, 2], 0),
          (![0, -77, -80, 1], 0), (![20, -117, -80, 1], 0), (![-1, -112, -83, 1], 0),
          (![3, -112, -83, 1], 0), (![1, -123, -80, 1], 0), (![7, -77, -80, 1], 0),
          (![6, -126, -72, 6], 0), (![30, -100, -80, 2], 0), (![6, -123, -80, 1], 0),
          (![6, -69, -78, 3], 0), (![10, -111, -83, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block032_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 32
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block033Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -115, -83, 1], 0), (![14, -125, -78, 1], 0), (![4, -127, -78, 1], 0),
          (![4, -118, -82, 2], 0), (![36, -74, -76, 2], 0), (![-1, -103, -84, 1], 0),
          (![3, -103, -84, 1], 0), (![4, -104, -84, 1], 0), (![22, -44, -66, 11], 0),
          (![3, -109, -84, 1], 0), (![15, -77, -80, 1], 0), (![2, -102, -84, 2], 0),
          (![4, -76, -80, 4], 0), (![27, -63, -72, 9], 0), (![1, -97, -84, 1], 0),
          (![9, -108, -84, 1], 0), (![0, -108, -84, 3], 0), (![3, -113, -84, 1], 0),
          (![6, -97, -84, 1], 0), (![0, -80, -80, 8], 0), (![18, -10, -56, 2], 0),
          (![1, -73, -80, 1], 0), (![8, -113, -84, 1], 0), (![-1, -94, -84, 1], 0),
          (![3, -94, -84, 1], 0), (![0, -127, -80, 1], 0), (![-1, -93, -84, 1], 0),
          (![12, -102, -84, 2], 0), (![6, -122, -82, 2], 0), (![1, -117, -84, 1], 0),
          (![7, -127, -80, 1], 0), (![48, -102, -75, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block033_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 33
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block034Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -110, -85, 1], 0), (![6, -117, -84, 1], 0), (![0, -93, -84, 3], 0),
          (![2, -92, -84, 2], 0), (![14, -74, -80, 2], 0), (![-1, -119, -84, 1], 0),
          (![3, -119, -84, 1], 0), (![-37, -37, -37, 37], 0), (![1, -114, -85, 1], 0),
          (![11, -117, -84, 1], 0), (![23, -61, -76, 1], 0), (![24, -62, -76, 2], 0),
          (![0, -120, -80, 8], 0), (![21, -105, -84, 1], 0), (![4, -89, -84, 1], 0),
          (![12, -110, -85, 1], 0), (![7, -115, -85, 1], 0), (![-3, -63, -78, 3], 0),
          (![37, -87, -80, 1], 0), (![52, -116, -56, 4], 0), (![-6, -114, -84, 6], 0),
          (![9, -89, -84, 1], 0), (![21, -97, -84, 1], 0), (![7, -117, -85, 1], 0),
          (![2, -108, -86, 1], 0), (![0, -33, -66, 11], 0), (![0, -103, -86, 1], 0),
          (![2, -122, -84, 2], 0), (![-2, -110, -86, 2], 0), (![35, -119, -70, 7], 0),
          (![15, -131, -78, 1], 0), (![0, -114, -86, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block034_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 34
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block035Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -106, -86, 1], 0), (![8, -111, -86, 1], 0), (![0, -99, -86, 1], 0),
          (![12, -126, -78, 6], 0), (![46, -114, -76, 2], 0), (![8, -101, -86, 1], 0),
          (![0, -123, -84, 3], 0), (![0, -122, -85, 1], 0), (![5, -98, -86, 1], 0),
          (![12, -103, -86, 1], 0), (![13, -111, -86, 1], 0), (![12, -122, -84, 2], 0),
          (![0, -68, -80, 4], 0), (![10, -99, -86, 1], 0), (![2, -119, -86, 1], 0),
          (![15, -104, -86, 1], 0), (![7, -112, -84, 7], 0), (![5, -119, -86, 1], 0),
          (![15, -113, -86, 1], 0), (![-4, -124, -84, 4], 0), (![6, -54, -76, 2], 0),
          (![21, -93, -84, 3], 0), (![46, -99, -80, 1], 0), (![6, -111, -87, 1], 0),
          (![-3, -126, -84, 3], 0), (![2, -93, -86, 1], 0), (![15, -61, -78, 1], 0),
          (![2, -82, -84, 2], 0), (![6, -120, -86, 2], 0), (![0, -117, -78, 13], 0),
          (![9, -121, -86, 1], 0), (![6, -116, -87, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block035_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 35
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block036Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![17, -98, -86, 1], 0), (![31, 31, 0, 31], 0), (![5, -123, -86, 1], 0),
          (![-38, -38, -38, 38], 0), (![0, -134, -80, 2], 0), (![7, -123, -86, 1], 0),
          (![12, -93, -86, 1], 0), (![-3, -117, -87, 3], 0), (![22, -126, -83, 1], 0),
          (![8, -91, -86, 1], 0), (![18, -135, -72, 3], 0), (![12, -82, -84, 2], 0),
          (![12, -124, -84, 4], 0), (![-1, -107, -88, 1], 0), (![3, -107, -88, 1], 0),
          (![2, -106, -88, 1], 0), (![26, -122, -84, 1], 0), (![3, -105, -88, 1], 0),
          (![4, -115, -88, 1], 0), (![20, -44, -72, 4], 0), (![2, -114, -88, 2], 0),
          (![14, -91, -86, 1], 0), (![4, -117, -88, 1], 0), (![3, -102, -88, 1], 0),
          (![10, -106, -88, 1], 0), (![12, -81, -84, 3], 0), (![12, -111, -88, 1], 0),
          (![-2, -118, -88, 2], 0), (![24, -108, -84, 6], 0), (![9, -117, -88, 1], 0),
          (![36, -97, -84, 1], 0), (![4, -120, -88, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block036_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 36
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block037Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -116, -88, 1], 0), (![2, -121, -88, 1], 0), (![10, -101, -88, 1], 0),
          (![2, -120, -88, 2], 0), (![-2, -98, -88, 2], 0), (![13, -117, -88, 1], 0),
          (![12, -101, -88, 1], 0), (![-1, -113, -89, 1], 0), (![3, -113, -89, 1], 0),
          (![7, -129, -86, 1], 0), (![10, -121, -88, 1], 0), (![-6, -78, -84, 6], 0),
          (![52, -60, -72, 4], 0), (![8, -97, -88, 1], 0), (![-9, -135, -72, 9], 0),
          (![8, -114, -89, 1], 0), (![-1, -119, -89, 1], 0), (![-1, -125, -88, 1], 0),
          (![3, -125, -88, 1], 0), (![-8, -136, -64, 8], 0), (![18, -106, -88, 2], 0),
          (![13, -133, -84, 1], 0), (![13, -97, -88, 1], 0), (![9, -118, -89, 1], 0),
          (![11, -117, -89, 1], 0), (![14, -97, -88, 1], 0), (![9, -131, -86, 1], 0),
          (![-2, -126, -88, 2], 0), (![10, -136, -82, 2], 0), (![12, -39, -72, 3], 0),
          (![17, -129, -86, 1], 0), (![14, -133, -77, 7], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block037_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 37
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block038Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-39, -39, -39, 39], 0), (![24, -107, -88, 1], 0), (![0, -115, -90, 1], 0),
          (![12, -124, -88, 2], 0), (![8, -126, -88, 2], 0), (![0, -117, -90, 1], 0),
          (![2, -107, -90, 1], 0), (![1, -118, -90, 1], 0), (![6, -108, -90, 1], 0),
          (![1, -119, -90, 1], 0), (![2, -105, -90, 1], 0), (![42, -102, -84, 2], 0),
          (![32, 32, 0, 32], 0), (![5, -105, -90, 1], 0), (![10, -91, -88, 1], 0),
          (![27, -117, -81, 9], 0), (![0, -122, -90, 1], 0), (![12, -115, -90, 1], 0),
          (![21, -63, 0, 21], 0), (![8, -60, -80, 4], 0), (![2, -130, -88, 2], 0),
          (![11, -119, -90, 1], 0), (![13, -81, -86, 1], 0), (![15, -112, -90, 1], 0),
          (![11, -104, -90, 1], 0), (![27, -101, -88, 1], 0), (![15, -117, -90, 1], 0),
          (![32, -82, -84, 2], 0), (![0, -124, -90, 2], 0), (![19, -127, -88, 1], 0),
          (![5, -125, -90, 1], 0), (![3, -116, -91, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block038_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 38
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block039Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -118, -91, 1], 0), (![42, -111, -84, 3], 0), (![12, -131, -88, 1], 0),
          (![8, -88, -88, 2], 0), (![18, -78, -84, 6], 0), (![2, -127, -90, 1], 0),
          (![0, -97, -90, 1], 0), (![3, -121, -91, 1], 0), (![26, -117, -89, 1], 0),
          (![20, -91, -88, 1], 0), (![20, -107, -90, 1], 0), (![12, -58, -80, 2], 0),
          (![8, -140, -80, 4], 0), (![15, -79, -86, 1], 0), (![1, -129, -90, 1], 0),
          (![2, -124, -91, 1], 0), (![7, -123, -91, 1], 0), (![0, -95, -90, 1], 0),
          (![6, -129, -90, 1], 0), (![24, -48, -72, 12], 0), (![32, -114, -88, 2], 0),
          (![12, -97, -90, 1], 0), (![18, -117, -90, 3], 0), (![3, -126, -91, 1], 0),
          (![1, -116, -92, 1], 0), (![8, -135, -88, 1], 0), (![1, -111, -92, 1], 0),
          (![42, -122, -84, 2], 0), (![-2, -112, -92, 2], 0), (![1, -93, -90, 1], 0),
          (![1, -121, -92, 1], 0), (![2, -128, -91, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block039_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 39
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block040Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![15, -123, -91, 1], 0), (![6, -93, -90, 1], 0), (![6, -121, -92, 1], 0),
          (![0, -108, -92, 2], 0), (![-2, -122, -92, 2], 0), (![21, -105, -90, 3], 0),
          (![11, -111, -92, 1], 0), (![19, -121, -91, 1], 0), (![15, -126, -90, 3], 0),
          (![11, -93, -90, 1], 0), (![11, -121, -92, 1], 0), (![4, -106, -92, 2], 0),
          (![-4, -120, -92, 4], 0), (![38, -115, -88, 1], 0), (![23, -87, -88, 1], 0),
          (![3, -131, -91, 1], 0), (![6, -126, -92, 1], 0), (![2, -81, -88, 1], 0),
          (![16, -111, -92, 1], 0), (![20, -140, -80, 4], 0), (![-2, -102, -92, 2], 0),
          (![2, -135, -90, 1], 0), (![1, -101, -92, 1], 0), (![0, -90, -90, 3], 0),
          (![2, -121, -93, 1], 0), (![30, -105, -90, 1], 0), (![33, 33, 0, 33], 0),
          (![6, -102, -92, 2], 0), (![4, -128, -92, 2], 0), (![22, -95, -90, 1], 0),
          (![10, -135, -90, 1], 0), (![9, -120, -93, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block040_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 40
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block041Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -125, -93, 1], 0), (![21, 49, -28, 7], 0), (![1, -131, -92, 1], 0),
          (![2, -136, -90, 2], 0), (![60, -114, -80, 2], 0), (![21, -93, -90, 1], 0),
          (![6, -131, -92, 1], 0), (![-1, -127, -93, 1], 0), (![3, -127, -93, 1], 0),
          (![6, -135, -90, 3], 0), (![5, -87, -90, 1], 0), (![4, -98, -92, 2], 0),
          (![0, -36, -72, 12], 0), (![7, -87, -90, 1], 0), (![11, -131, -92, 1], 0),
          (![17, -116, -93, 1], 0), (![1, -96, -92, 1], 0), (![1, -115, -94, 1], 0),
          (![-1, -113, -94, 1], 0), (![48, -48, -64, 16], 0), (![0, -126, -84, 14], 0),
          (![-1, -123, -94, 1], 0), (![3, -123, -94, 1], 0), (![-1, -124, -94, 1], 0),
          (![1, -110, -94, 1], 0), (![9, -119, -94, 1], 0), (![-1, -109, -94, 1], 0),
          (![18, -138, -84, 6], 0), (![24, -108, -92, 2], 0), (![4, -109, -94, 1], 0),
          (![15, -135, -90, 3], 0), (![3, -108, -94, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block041_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 41
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block042Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-41, -41, -41, 41], 0), (![1, -107, -94, 1], 0), (![10, -85, -90, 1], 0),
          (![20, -128, -92, 2], 0), (![66, -70, -76, 2], 0), (![6, -107, -94, 1], 0),
          (![12, -85, -90, 1], 0), (![10, -138, -91, 1], 0), (![19, -127, -93, 1], 0),
          (![16, -115, -94, 1], 0), (![21, -131, -92, 1], 0), (![22, -66, 0, 22], 0),
          (![16, -56, -80, 8], 0), (![36, -111, -90, 3], 0), (![9, -129, -94, 1], 0),
          (![2, -122, -95, 1], 0), (![0, -90, -90, 9], 0), (![18, -113, -94, 1], 0),
          (![4, -103, -94, 1], 0), (![0, -148, -80, 4], 0), (![0, -138, -92, 2], 0),
          (![27, -135, -90, 1], 0), (![13, -129, -94, 1], 0), (![10, -120, -95, 1], 0),
          (![2, -127, -95, 1], 0), (![3, -133, -94, 1], 0), (![31, -133, -90, 1], 0),
          (![2, -74, -88, 2], 0), (![14, -136, -92, 2], 0), (![6, -143, -90, 1], 0),
          (![8, -133, -94, 1], 0), (![12, -144, -87, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block042_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 42
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block043Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![18, -128, -94, 1], 0), (![13, -103, -94, 1], 0), (![0, -81, -90, 3], 0),
          (![22, -138, -90, 2], 0), (![-2, -146, -88, 2], 0), (![-1, -99, -94, 1], 0),
          (![3, -99, -94, 1], 0), (![7, -130, -95, 1], 0), (![15, -125, -95, 1], 0),
          (![-1, -121, -96, 1], 0), (![0, -123, -96, 1], 0), (![34, 34, 0, 34], 0),
          (![40, -60, -80, 4], 0), (![26, -115, -94, 1], 0), (![7, -119, -96, 1], 0),
          (![-1, -126, -96, 1], 0), (![3, -126, -96, 1], 0), (![0, -135, -90, 9], 0),
          (![6, -137, -94, 1], 0), (![-4, -140, -92, 4], 0), (![36, -138, -60, 6], 0),
          (![-1, -111, -96, 1], 0), (![0, -129, -96, 1], 0), (![5, -128, -96, 1], 0),
          (![10, -114, -96, 1], 0), (![12, -123, -96, 1], 0), (![10, -113, -96, 1], 0),
          (![-2, -110, -96, 2], 0), (![24, -140, -90, 2], 0), (![-1, -131, -96, 1], 0),
          (![3, -131, -96, 1], 0), (![0, -108, -96, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block043_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 43
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block044Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![13, -140, -93, 1], 0), (![7, -109, -96, 1], 0), (![8, -139, -94, 1], 0),
          (![-42, -42, -42, 42], 0), (![6, -130, -96, 2], 0), (![0, -133, -96, 1], 0),
          (![21, -141, -90, 3], 0), (![-1, -106, -96, 1], 0), (![3, -106, -96, 1], 0),
          (![2, -77, -90, 1], 0), (![7, -133, -96, 1], 0), (![10, -86, -92, 2], 0),
          (![4, -128, -96, 4], 0), (![10, -147, -90, 1], 0), (![14, -139, -94, 1], 0),
          (![7, -134, -96, 1], 0), (![0, -104, -96, 1], 0), (![15, -109, -96, 1], 0),
          (![36, -131, -92, 1], 0), (![-4, -132, -96, 4], 0), (![6, -134, -96, 2], 0),
          (![3, -147, -90, 3], 0), (![7, -147, -84, 7], 0), (![2, -140, -95, 1], 0),
          (![30, -129, -93, 3], 0), (![5, -103, -96, 1], 0), (![15, -133, -96, 1], 0),
          (![16, -130, -96, 2], 0), (![8, -104, -96, 2], 0), (![24, -121, -96, 1], 0),
          (![19, -131, -96, 1], 0), (![2, -138, -96, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block044_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 44
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block045Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -140, -95, 1], 0), (![-1, -101, -96, 1], 0), (![3, -101, -96, 1], 0),
          (![24, -144, -90, 2], 0), (![-2, -82, -92, 2], 0), (![2, -139, -96, 1], 0),
          (![-1, -127, -98, 1], 0), (![6, -144, -93, 3], 0), (![5, -126, -98, 1], 0),
          (![3, -117, -98, 1], 0), (![6, -75, -90, 3], 0), (![10, -102, -96, 2], 0),
          (![12, -132, -96, 4], 0), (![3, -115, -98, 1], 0), (![8, -117, -98, 1], 0),
          (![4, -130, -98, 1], 0), (![28, -116, -96, 1], 0), (![-1, -141, -96, 1], 0),
          (![5, -131, -98, 1], 0), (![40, -136, -80, 8], 0), (![14, -102, -96, 2], 0),
          (![7, -131, -98, 1], 0), (![8, -89, -94, 1], 0), (![14, -120, -98, 1], 0),
          (![30, -118, -96, 1], 0), (![18, -147, -90, 3], 0), (![5, -111, -98, 1], 0),
          (![40, -98, -92, 2], 0), (![12, -108, -96, 6], 0), (![-1, -135, -98, 1], 0),
          (![3, -135, -98, 1], 0), (![15, -116, -98, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block045_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 45
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block046Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -124, -99, 1], 0), (![28, -139, -94, 1], 0), (![18, -125, -98, 1], 0),
          (![12, -130, -98, 2], 0), (![30, -122, -96, 2], 0), (![15, -131, -98, 1], 0),
          (![6, -87, -94, 1], 0), (![-43, -43, -43, 43], 0), (![25, -104, -96, 1], 0),
          (![23, -69, 0, 23], 0), (![4, -107, -98, 1], 0), (![0, -138, -96, 6], 0),
          (![8, -128, -96, 8], 0), (![8, -137, -98, 1], 0), (![66, -93, -84, 3], 0),
          (![26, -52, -78, 13], 0), (![3, -133, -99, 1], 0), (![9, -107, -98, 1], 0),
          (![-1, -105, -98, 1], 0), (![24, -108, -96, 4], 0), (![-2, -94, -96, 2], 0),
          (![4, -105, -98, 1], 0), (![13, -137, -98, 1], 0), (![14, -128, -99, 1], 0),
          (![11, -132, -99, 1], 0), (![13, -107, -98, 1], 0), (![24, -127, -98, 1], 0),
          (![6, -94, -96, 2], 0), (![2, -140, -98, 2], 0), (![21, -153, -84, 3], 0),
          (![51, -51, -68, 17], 0), (![1, -124, -100, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block046_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 46
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 047 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block047Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-3, -135, -99, 3], 0), (![7, -141, -98, 1], 0), (![5, -127, -100, 1], 0),
          (![0, -124, -100, 2], 0), (![2, -126, -100, 2], 0), (![-7, -133, -98, 7], 0),
          (![18, -107, -98, 1], 0), (![0, -132, -100, 1], 0), (![7, -130, -100, 1], 0),
          (![2, -117, -100, 1], 0), (![21, -87, -94, 1], 0), (![2, -118, -100, 2], 0),
          (![-4, -92, -96, 4], 0), (![12, -125, -100, 1], 0), (![2, -115, -100, 1], 0),
          (![0, -138, -99, 3], 0), (![6, -134, -100, 1], 0), (![5, -115, -100, 1], 0),
          (![-9, -153, -72, 9], 0), (![0, -128, -100, 4], 0), (![0, -114, -100, 2], 0),
          (![1, -113, -100, 1], 0), (![0, -137, -100, 1], 0), (![16, -124, -100, 1], 0),
          (![14, -147, -91, 7], 0), (![6, -113, -100, 1], 0), (![17, -127, -100, 1], 0),
          (![12, -118, -100, 2], 0), (![14, -120, -100, 2], 0), (![8, -145, -98, 1], 0),
          (![9, -145, -98, 1], 0), (![2, -129, -101, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block047_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 47
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block047Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 048 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block048Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -131, -101, 1], 0), (![30, -75, -90, 3], 0), (![23, -105, -98, 1], 0),
          (![-2, -146, -98, 2], 0), (![30, -114, -96, 6], 0), (![12, -137, -100, 1], 0),
          (![1, -109, -100, 1], 0), (![0, -134, -101, 1], 0), (![10, -129, -101, 1], 0),
          (![17, -115, -100, 1], 0), (![6, -109, -100, 1], 0), (![14, -114, -100, 2], 0),
          (![-44, -44, -44, 44], 0), (![16, -113, -100, 1], 0), (![12, -89, -96, 1], 0),
          (![4, -136, -101, 1], 0), (![14, -143, -99, 1], 0), (![0, -107, -100, 1], 0),
          (![0, -39, -78, 13], 0), (![36, 36, 0, 36], 0), (![22, -126, -100, 2], 0),
          (![21, -69, -90, 1], 0), (![18, -69, -90, 3], 0), (![5, -138, -101, 1], 0),
          (![2, -139, -101, 1], 0), (![32, -143, -96, 1], 0), (![2, -153, -96, 1], 0),
          (![2, -106, -100, 2], 0), (![24, -124, -100, 2], 0), (![0, -105, -100, 1], 0),
          (![16, -109, -100, 1], 0), (![18, -131, -101, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block048_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 48
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block048Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 049 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block049Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -141, -101, 1], 0), (![2, -145, -100, 1], 0), (![7, -105, -100, 1], 0),
          (![-2, -132, -102, 2], 0), (![18, -150, -96, 2], 0), (![-3, -129, -102, 3], 0),
          (![15, -107, -100, 1], 0), (![9, -150, -98, 1], 0), (![-3, -132, -102, 3], 0),
          (![27, -117, -100, 1], 0), (![1, -103, -100, 1], 0), (![12, -106, -100, 2], 0),
          (![80, -108, -80, 4], 0), (![7, -151, -98, 1], 0), (![2, -147, -100, 1], 0),
          (![17, -138, -101, 1], 0), (![0, -144, -101, 1], 0), (![5, -147, -100, 1], 0),
          (![15, -105, -100, 1], 0), (![16, -152, -88, 8], 0), (![8, -154, -96, 2], 0),
          (![23, -147, -98, 1], 0), (![11, -103, -100, 1], 0), (![9, -132, -102, 3], 0),
          (![20, -138, -101, 1], 0), (![32, -127, -100, 1], 0), (![12, -129, -102, 3], 0),
          (![26, -90, -96, 2], 0), (![2, -148, -100, 2], 0), (![33, -77, -88, 11], 0),
          (![30, -135, -100, 1], 0), (![4, -146, -101, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block049_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 49
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block049Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 050 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block050Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -135, -103, 1], 0), (![6, -149, -100, 1], 0), (![16, -103, -100, 1], 0),
          (![-2, -142, -102, 2], 0), (![32, -126, -100, 2], 0), (![20, -145, -100, 1], 0),
          (![42, -131, -98, 1], 0), (![28, -126, -98, 7], 0), (![7, -136, -103, 1], 0),
          (![3, -141, -102, 3], 0), (![28, -147, -98, 1], 0), (![0, -150, -100, 2], 0),
          (![24, -72, 0, 24], 0), (![6, -99, -100, 1], 0), (![-1, -155, -98, 1], 0),
          (![-1, -140, -103, 1], 0), (![3, -140, -103, 1], 0), (![4, -155, -98, 1], 0),
          (![20, -147, -100, 1], 0), (![-4, -156, -96, 4], 0), (![2, -98, -100, 2], 0),
          (![11, -99, -100, 1], 0), (![15, -83, -96, 1], 0), (![-1, -142, -103, 1], 0),
          (![3, -142, -103, 1], 0), (![-1, -129, -104, 1], 0), (![-7, -91, -98, 7], 0),
          (![42, -114, -96, 6], 0), (![4, -146, -102, 2], 0), (![1, -125, -104, 1], 0),
          (![33, -69, -90, 3], 0), (![18, -135, -103, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block050_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 50
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block050Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 051 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block051Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -124, -104, 1], 0), (![6, -125, -104, 1], 0), (![4, -123, -104, 1], 0),
          (![48, -104, -96, 2], 0), (![12, -98, -100, 2], 0), (![21, -149, -100, 1], 0),
          (![-1, -139, -104, 1], 0), (![6, -122, -104, 1], 0), (![1, -120, -104, 1], 0),
          (![4, -139, -104, 1], 0), (![37, 37, 0, 37], 0), (![6, -162, -92, 2], 0),
          (![-4, -124, -104, 4], 0), (![18, -141, -102, 3], 0), (![27, -147, -100, 1], 0),
          (![-1, -118, -104, 1], 0), (![36, -138, -99, 3], 0), (![13, -123, -104, 1], 0),
          (![8, -119, -104, 1], 0), (![0, -136, -104, 4], 0), (![20, -150, -100, 2], 0),
          (![-1, -143, -104, 1], 0), (![3, -143, -104, 1], 0), (![14, -138, -104, 1], 0),
          (![0, -132, -105, 1], 0), (![18, -133, -104, 1], 0), (![19, -129, -104, 1], 0),
          (![4, -94, -100, 2], 0), (![14, -148, -102, 2], 0), (![30, -147, -100, 1], 0),
          (![1, -145, -104, 1], 0), (![3, -150, -102, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block051_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 51
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block051Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 052 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block052Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -138, -105, 1], 0), (![-1, -85, -98, 1], 0), (![27, -117, -102, 3], 0),
          (![-2, -152, -102, 2], 0), (![10, -94, -100, 2], 0), (![18, -139, -104, 1], 0),
          (![15, -155, -100, 1], 0), (![6, -139, -105, 1], 0), (![5, -140, -105, 1], 0),
          (![1, -147, -104, 1], 0), (![11, -145, -104, 1], 0), (![42, -118, -100, 2], 0),
          (![-4, -144, -104, 4], 0), (![6, -147, -104, 1], 0), (![9, -113, -104, 1], 0),
          (![5, -142, -105, 1], 0), (![15, -135, -105, 1], 0), (![0, -165, -90, 3], 0),
          (![44, -91, -96, 1], 0), (![8, -116, -104, 4], 0), (![54, -54, -72, 18], 0),
          (![11, -147, -104, 1], 0), (![4, -149, -104, 1], 0), (![9, -148, -104, 1], 0),
          (![0, -134, -106, 1], 0), (![2, -133, -106, 1], 0), (![2, -129, -106, 1], 0),
          (![10, -162, -96, 2], 0), (![-46, -46, -46, 46], 0), (![5, -129, -106, 1], 0),
          (![28, -129, -104, 1], 0), (![6, -150, -104, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block052_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 52
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block052Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 053 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block053Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -126, -106, 1], 0), (![9, -131, -106, 1], 0), (![5, -139, -106, 1], 0),
          (![18, -156, -96, 6], 0), (![4, -90, -100, 2], 0), (![7, -139, -106, 1], 0),
          (![24, -147, -102, 3], 0), (![9, -126, -106, 1], 0), (![7, -124, -106, 1], 0),
          (![21, -91, -98, 7], 0), (![0, -143, -106, 1], 0), (![60, -122, -96, 2], 0),
          (![56, -116, -96, 4], 0), (![9, -141, -106, 1], 0), (![4, -121, -106, 1], 0),
          (![2, -144, -106, 1], 0), (![15, -128, -106, 1], 0), (![3, -153, -104, 1], 0),
          (![18, -149, -104, 1], 0), (![24, 56, -32, 8], 0), (![32, -98, -100, 2], 0),
          (![18, -63, -90, 9], 0), (![18, -131, -106, 1], 0), (![15, -147, -105, 1], 0),
          (![21, -135, -105, 3], 0), (![12, -143, -106, 1], 0), (![17, -139, -106, 1], 0),
          (![42, -106, -100, 2], 0), (![28, -56, -84, 14], 0), (![13, -121, -106, 1], 0),
          (![10, -119, -106, 1], 0), (![9, -146, -106, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block053_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 53
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block053Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 054 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block054Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -148, -106, 1], 0), (![17, -123, -106, 1], 0), (![12, -119, -106, 1], 0),
          (![14, -142, -106, 2], 0), (![38, 38, 0, 38], 0), (![0, -149, -106, 1], 0),
          (![28, -85, -98, 1], 0), (![6, -150, -105, 3], 0), (![34, -138, -104, 1], 0),
          (![1, -163, -100, 1], 0), (![-3, -159, -102, 3], 0), (![20, -90, -100, 2], 0),
          (![0, -144, -96, 16], 0), (![3, -103, -104, 1], 0), (![36, -153, -100, 1], 0),
          (![22, -124, -106, 1], 0), (![5, -114, -106, 1], 0), (![19, -153, -104, 1], 0),
          (![4, -151, -106, 1], 0), (![20, -164, -72, 4], 0), (![50, -114, -100, 2], 0),
          (![11, -163, -100, 1], 0), (![5, -113, -106, 1], 0), (![20, -150, -105, 1], 0),
          (![0, -136, -108, 1], 0), (![9, -159, -102, 3], 0), (![0, -131, -108, 1], 0),
          (![24, -90, -100, 2], 0), (![6, -156, -102, 6], 0), (![0, -153, -106, 1], 0),
          (![0, -141, -108, 1], 0), (![4, -140, -108, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block054_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 54
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block054Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 055 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block055Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -142, -108, 1], 0), (![9, -135, -108, 1], 0), (![4, -111, -106, 1], 0),
          (![-2, -128, -108, 2], 0), (![6, -138, -108, 2], 0), (![10, -131, -108, 1], 0),
          (![27, -123, -106, 1], 0), (![-47, -47, -47, 47], 0), (![17, -114, -106, 1], 0),
          (![-1, -145, -108, 1], 0), (![3, -145, -108, 1], 0), (![96, -66, -72, 6], 0),
          (![8, -156, -104, 4], 0), (![12, -141, -108, 1], 0), (![6, -129, -108, 3], 0),
          (![10, -126, -108, 1], 0), (![25, -118, -106, 1], 0), (![13, -111, -106, 1], 0),
          (![4, -147, -108, 1], 0), (![16, -104, -104, 4], 0), (![42, -98, -100, 2], 0),
          (![14, -127, -108, 1], 0), (![0, -121, -108, 1], 0), (![10, -146, -108, 1], 0),
          (![41, -120, -104, 1], 0), (![9, -147, -108, 1], 0), (![14, -125, -108, 1], 0),
          (![8, -146, -108, 2], 0), (![12, -144, -108, 2], 0), (![0, -147, -108, 3], 0),
          (![-11, -165, -88, 11], 0), (![1, -142, -109, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block055_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 55
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block055Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 056 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block056Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![15, -132, -108, 3], 0), (![10, -121, -108, 1], 0), (![0, -151, -108, 1], 0),
          (![8, -148, -108, 2], 0), (![2, -150, -108, 2], 0), (![12, -121, -108, 1], 0),
          (![22, -131, -108, 1], 0), (![39, -150, -103, 1], 0), (![4, -106, -106, 1], 0),
          (![19, -125, -108, 1], 0), (![-1, -117, -108, 1], 0), (![0, -42, -84, 14], 0),
          (![64, -128, -96, 4], 0), (![4, -117, -108, 1], 0), (![18, -147, -108, 1], 0),
          (![15, -144, -108, 3], 0), (![6, -147, -109, 1], 0), (![12, -151, -108, 1], 0),
          (![0, -117, -108, 3], 0), (![20, -156, -104, 4], 0), (![12, -150, -108, 2], 0),
          (![10, -159, -106, 1], 0), (![-1, -115, -108, 1], 0), (![8, -148, -109, 1], 0),
          (![1, -150, -109, 1], 0), (![4, -115, -108, 1], 0), (![0, -135, -110, 1], 0),
          (![2, -154, -108, 2], 0), (![8, -116, -108, 2], 0), (![1, -133, -110, 1], 0),
          (![21, -161, -98, 7], 0), (![2, -132, -110, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block056_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 56
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block056Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 057 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block057Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -142, -110, 1], 0), (![39, 39, 0, 39], 0), (![9, -155, -108, 1], 0),
          (![4, -140, -110, 2], 0), (![-6, -150, -108, 6], 0), (![1, -129, -110, 1], 0),
          (![5, -145, -110, 1], 0), (![-1, -153, -109, 1], 0), (![10, -132, -110, 1], 0),
          (![0, -147, -110, 1], 0), (![0, -127, -110, 1], 0), (![12, -154, -108, 2], 0),
          (![-4, -164, -104, 4], 0), (![14, -155, -108, 1], 0), (![7, -147, -110, 1], 0),
          (![33, -143, -99, 11], 0), (![6, -148, -110, 1], 0), (![11, -129, -110, 1], 0),
          (![2, -125, -110, 1], 0), (![-48, -48, -48, 48], 0), (![-2, -158, -108, 2], 0),
          (![5, -125, -110, 1], 0), (![45, -153, -90, 9], 0), (![5, -150, -110, 1], 0),
          (![11, -148, -110, 1], 0), (![12, -127, -110, 1], 0), (![1, -123, -110, 1], 0),
          (![6, -158, -108, 2], 0), (![4, -150, -110, 2], 0), (![16, -129, -110, 1], 0),
          (![6, -123, -110, 1], 0), (![2, -143, -111, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block057_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 57
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block057Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 058 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block058Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -144, -111, 1], 0), (![12, -111, -108, 1], 0), (![21, -139, -110, 1], 0),
          (![12, -148, -110, 2], 0), (![14, -170, -100, 2], 0), (![0, -159, -108, 3], 0),
          (![11, -123, -110, 1], 0), (![1, -154, -110, 1], 0), (![3, -138, -111, 3], 0),
          (![19, -157, -108, 1], 0), (![24, -115, -108, 1], 0), (![22, -154, -108, 2], 0),
          (![8, -168, -96, 8], 0), (![2, -155, -110, 1], 0), (![7, -99, -106, 1], 0),
          (![7, -148, -111, 1], 0), (![15, -139, -111, 1], 0), (![10, -161, -108, 1], 0),
          (![16, -123, -110, 1], 0), (![8, -92, -104, 4], 0), (![28, -118, -108, 2], 0),
          (![57, -57, -76, 19], 0), (![10, -155, -110, 1], 0), (![9, -144, -108, 9], 0),
          (![20, -150, -110, 1], 0), (![2, -157, -110, 1], 0), (![24, -153, -108, 3], 0),
          (![64, -114, -100, 2], 0), (![22, -146, -110, 2], 0), (![1, -141, -112, 1], 0),
          (![5, -117, -110, 1], 0), (![1, -136, -112, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block058_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 58
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block058Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 059 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block059Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![14, -159, -109, 1], 0), (![6, -141, -112, 1], 0), (![10, -157, -110, 1], 0),
          (![0, -136, -112, 2], 0), (![26, -78, 0, 26], 0), (![39, -127, -108, 1], 0),
          (![12, -157, -110, 1], 0), (![6, -146, -112, 1], 0), (![22, -152, -110, 1], 0),
          (![27, -153, -108, 3], 0), (![-1, -165, -108, 1], 0), (![4, -146, -112, 2], 0),
          (![36, -84, -96, 12], 0), (![42, -161, -70, 7], 0), (![7, -115, -110, 1], 0),
          (![11, -146, -112, 1], 0), (![1, -114, -110, 1], 0), (![1, -151, -112, 1], 0),
          (![27, -125, -110, 1], 0), (![0, -144, -112, 4], 0), (![10, -146, -112, 2], 0),
          (![6, -151, -112, 1], 0), (![17, -117, -110, 1], 0), (![16, -136, -112, 1], 0),
          (![2, -158, -111, 1], 0), (![31, -129, -110, 1], 0), (![10, -169, -106, 1], 0),
          (![-6, -162, -108, 6], 0), (![30, -144, -110, 2], 0), (![11, -151, -112, 1], 0),
          (![36, -147, -108, 3], 0), (![2, -141, -113, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block059_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 59
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block059Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 060 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block060Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-49, -49, -49, 49], 0), (![16, -131, -112, 1], 0), (![32, -147, -110, 1], 0),
          (![8, -152, -112, 2], 0), (![18, -142, -112, 2], 0), (![21, -141, -112, 1], 0),
          (![33, -157, -108, 1], 0), (![9, -142, -113, 1], 0), (![10, -141, -113, 1], 0),
          (![16, -151, -112, 1], 0), (![36, -139, -110, 1], 0), (![10, -126, -112, 2], 0),
          (![64, -136, -100, 4], 0), (![39, -123, -108, 3], 0), (![31, -123, -110, 1], 0),
          (![2, -151, -113, 1], 0), (![18, -153, -111, 3], 0), (![21, -131, -112, 1], 0),
          (![23, -89, -104, 1], 0), (![0, -124, -112, 4], 0), (![14, -126, -112, 2], 0),
          (![1, -121, -112, 1], 0), (![38, -155, -108, 1], 0), (![14, -147, -113, 1], 0),
          (![8, -152, -113, 1], 0), (![6, -121, -112, 1], 0), (![7, -165, -110, 1], 0),
          (![4, -158, -112, 2], 0), (![18, -152, -112, 2], 0), (![12, -101, -108, 1], 0),
          (![24, -165, -108, 1], 0), (![27, -108, -108, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block060_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 60
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block060Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 061 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block061Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -144, -114, 1], 0), (![11, -121, -112, 1], 0), (![30, -159, -108, 3], 0),
          (![14, -156, -112, 2], 0), (![10, -158, -112, 2], 0), (![1, -137, -114, 1], 0),
          (![18, -171, -106, 1], 0), (![3, -148, -114, 1], 0), (![3, -157, -113, 1], 0),
          (![1, -135, -114, 1], 0), (![9, -139, -114, 1], 0), (![0, -118, -112, 2], 0),
          (![-4, -84, -104, 4], 0), (![0, -153, -102, 17], 0), (![8, -149, -114, 1], 0),
          (![21, -156, -112, 1], 0), (![12, -156, -113, 1], 0), (![-3, -135, -114, 3], 0),
          (![-1, -153, -114, 1], 0), (![-8, -152, -112, 8], 0), (![18, -162, -108, 6], 0),
          (![4, -153, -114, 1], 0), (![9, -133, -114, 1], 0), (![1, -116, -112, 1], 0),
          (![1, -130, -114, 1], 0), (![12, -171, -108, 1], 0), (![1, -155, -114, 1], 0),
          (![8, -162, -112, 2], 0), (![4, -116, -112, 2], 0), (![16, -137, -114, 1], 0),
          (![4, -129, -114, 1], 0), (![9, -154, -114, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block061_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 61
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block061Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 062 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block062Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -128, -114, 1], 0), (![14, -133, -114, 1], 0), (![17, -167, -110, 1], 0),
          (![-6, -144, -114, 6], 0), (![46, -170, -96, 2], 0), (![9, -129, -114, 1], 0),
          (![6, -153, -114, 3], 0), (![6, -144, -115, 1], 0), (![7, -145, -115, 1], 0),
          (![19, -149, -114, 1], 0), (![10, -105, -110, 1], 0), (![10, -70, -100, 2], 0),
          (![16, -168, -104, 8], 0), (![-1, -159, -114, 1], 0), (![3, -159, -114, 1], 0),
          (![14, -126, -112, 7], 0), (![9, -158, -114, 1], 0), (![18, -153, -114, 1], 0),
          (![16, -155, -114, 1], 0), (![0, -164, -112, 4], 0), (![4, -166, -112, 2], 0),
          (![45, -117, -108, 3], 0), (![47, -135, -110, 1], 0), (![3, -124, -114, 1], 0),
          (![18, -171, -99, 9], 0), (![36, -131, -112, 1], 0), (![18, -129, -114, 1], 0),
          (![36, -142, -112, 2], 0), (![28, -168, -108, 2], 0), (![3, -123, -114, 1], 0),
          (![45, -125, -110, 1], 0), (![15, -150, -115, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block062_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 62
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block062Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 063 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block063Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -157, -115, 1], 0), (![41, 41, 0, 41], 0), (![0, -161, -112, 7], 0),
          (![0, -168, -112, 2], 0), (![24, -118, -112, 2], 0), (![-1, -163, -114, 1], 0),
          (![2, -143, -116, 1], 0), (![12, -126, -114, 3], 0), (![5, -144, -116, 1], 0),
          (![2, -149, -116, 1], 0), (![6, -123, -114, 3], 0), (![0, -142, -116, 2], 0),
          (![28, -124, -112, 4], 0), (![3, -151, -116, 1], 0), (![8, -141, -116, 1], 0),
          (![2, -160, -115, 1], 0), (![0, -110, -110, 11], 0), (![2, -153, -116, 1], 0),
          (![8, -151, -116, 1], 0), (![-4, -168, -112, 4], 0), (![6, -150, -116, 2], 0),
          (![10, -139, -116, 1], 0), (![12, -149, -116, 1], 0), (![10, -138, -116, 1], 0),
          (![2, -134, -116, 1], 0), (![27, -81, 0, 27], 0), (![10, -153, -116, 1], 0),
          (![-2, -134, -116, 2], 0), (![18, -144, -114, 6], 0), (![19, -123, -114, 1], 0),
          (![5, -133, -116, 1], 0), (![7, -162, -115, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block063_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 63
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block063Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 064 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block064Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -156, -116, 1], 0), (![7, -133, -116, 1], 0), (![1, -167, -114, 1], 0),
          (![0, -132, -116, 2], 0), (![8, -134, -116, 2], 0), (![3, -131, -116, 1], 0),
          (![2, -159, -116, 1], 0), (![7, -158, -116, 1], 0), (![1, -146, -117, 1], 0),
          (![5, -159, -116, 1], 0), (![8, -131, -116, 1], 0), (![60, -78, -96, 6], 0),
          (![-4, -156, -116, 4], 0), (![0, -129, -116, 1], 0), (![9, -165, -114, 3], 0),
          (![15, -162, -115, 1], 0), (![6, -151, -117, 1], 0), (![3, -161, -116, 1], 0),
          (![7, -129, -116, 1], 0), (![24, -180, -96, 4], 0), (![8, -130, -116, 2], 0),
          (![20, -153, -116, 1], 0), (![8, -161, -116, 1], 0), (![15, -158, -116, 1], 0),
          (![1, -156, -117, 1], 0), (![24, -163, -114, 1], 0), (![0, -163, -116, 1], 0),
          (![0, -162, -116, 2], 0), (![20, -152, -116, 2], 0), (![30, -153, -114, 3], 0),
          (![16, -117, -114, 1], 0), (![3, -126, -116, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block064_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 64
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block064Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 065 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block065Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-51, -51, -51, 51], 0), (![0, -165, -110, 11], 0), (![14, -161, -116, 1], 0),
          (![12, -176, -110, 2], 0), (![24, -142, -116, 2], 0), (![10, -163, -116, 1], 0),
          (![27, -143, -116, 1], 0), (![6, -168, -115, 1], 0), (![31, -154, -115, 1], 0),
          (![12, -163, -116, 1], 0), (![20, -159, -116, 1], 0), (![14, -106, -112, 2], 0),
          (![16, -108, -112, 4], 0), (![3, -147, -118, 1], 0), (![2, -151, -118, 1], 0),
          (![-3, -159, -117, 3], 0), (![3, -152, -118, 1], 0), (![35, -133, -112, 7], 0),
          (![-3, -171, -114, 3], 0), (![32, -144, -112, 8], 0), (![30, -182, -96, 2], 0),
          (![-1, -155, -118, 1], 0), (![3, -155, -118, 1], 0), (![8, -142, -118, 1], 0),
          (![2, -156, -118, 1], 0), (![22, -129, -116, 1], 0), (![-1, -157, -118, 1], 0),
          (![0, -122, -116, 2], 0), (![-2, -156, -118, 2], 0), (![4, -157, -118, 1], 0),
          (![4, -137, -118, 1], 0), (![5, -168, -116, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block065_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 65
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block065Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 066 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block066Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -136, -118, 1], 0), (![-3, -111, -114, 3], 0), (![23, -169, -114, 1], 0),
          (![-2, -158, -118, 2], 0), (![42, 42, 0, 42], 0), (![3, -135, -118, 1], 0),
          (![5, -169, -116, 1], 0), (![3, -160, -118, 1], 0), (![1, -166, -117, 1], 0),
          (![17, -151, -118, 1], 0), (![2, -161, -118, 1], 0), (![8, -102, -112, 2], 0),
          (![-8, -104, -112, 8], 0), (![5, -161, -118, 1], 0), (![25, -177, -110, 1], 0),
          (![-1, -149, -119, 1], 0), (![3, -149, -119, 1], 0), (![-1, -109, -114, 1], 0),
          (![20, -151, -118, 1], 0), (![-12, -180, -96, 12], 0),
          (![24, -162, -116, 2], 0), (![3, -171, -116, 1], 0), (![12, -111, -114, 3], 0),
          (![9, -162, -118, 1], 0), (![14, -160, -118, 1], 0), (![5, -131, -118, 1], 0),
          (![18, -137, -118, 1], 0), (![8, -170, -116, 2], 0), (![12, -160, -118, 2], 0),
          (![22, -123, -116, 1], 0), (![17, -169, -116, 1], 0),
          (![3, -158, -119, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block066_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 66
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block066Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 067 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block067Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -159, -119, 1], 0), (![19, -121, -116, 1], 0), (![33, -131, -116, 1], 0),
          (![22, -150, -118, 2], 0), (![20, -122, -116, 2], 0), (![36, -123, -114, 3], 0),
          (![9, -165, -118, 1], 0), (![11, -157, -119, 1], 0), (![6, -108, -114, 3], 0),
          (![24, -155, -118, 1], 0), (![23, -157, -118, 1], 0), (![30, -106, -112, 2], 0),
          (![16, -52, -96, 4], 0), (![-1, -127, -118, 1], 0), (![3, -127, -118, 1], 0),
          (![18, -132, -118, 1], 0), (![-1, -163, -119, 1], 0), (![8, -167, -118, 1], 0),
          (![9, -167, -118, 1], 0), (![-52, -52, -52, 52], 0), (![-2, -174, -116, 2], 0),
          (![1, -153, -120, 1], 0), (![0, -145, -120, 1], 0), (![18, -165, -117, 3], 0),
          (![1, -144, -120, 1], 0), (![6, -153, -120, 1], 0), (![27, 63, -36, 9], 0),
          (![0, -154, -120, 2], 0), (![0, -144, -120, 2], 0), (![7, -155, -120, 1], 0),
          (![5, -157, -120, 1], 0), (![6, -165, -119, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block067_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 67
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block067Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 068 of representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block068Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -170, -118, 1], 0), (![1, -159, -120, 1], 0), (![12, -147, -120, 1], 0),
          (![36, -172, -112, 2], 0), (![2, -158, -120, 2], 0), (![6, -159, -120, 1], 0),
          (![11, -143, -120, 1], 0), (![5, -160, -120, 1], 0), (![15, -150, -120, 1], 0),
          (![0, -141, -120, 3], 0), (![27, -161, -118, 1], 0), (![12, -146, -120, 2], 0),
          (![36, -156, -108, 12], 0), (![0, -137, -120, 1], 0), (![19, -127, -118, 1], 0),
          (![17, -152, -120, 1], 0), (![7, -162, -120, 1], 0), (![15, -157, -120, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block068_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code 68
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block068Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Witnesses :
    Fin 69 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block007Witnesses])
        (![oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block010Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block011Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block012Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block013Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block014Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block015Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block016Witnesses]))
      (Fin.append
        (![oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block017Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block018Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block019Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block020Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block021Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block022Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block023Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block024Witnesses])
        (![oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block025Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block026Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block027Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block028Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block029Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block030Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block031Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block032Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block033Witnesses])))
    (Fin.append
      (Fin.append
        (![oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block034Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block035Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block036Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block037Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block038Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block039Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block040Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block041Witnesses])
        (![oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block042Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block043Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block044Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block045Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block046Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block047Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block048Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block049Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block050Witnesses]))
      (Fin.append
        (![oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block051Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block052Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block053Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block054Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block055Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block056Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block057Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block058Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block059Witnesses])
        (![oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block060Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block061Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block062Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block063Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block064Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block065Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block066Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block067Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block068Witnesses])))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative239_checked :
    ∀ b : Fin 69,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block010_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block011_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block012_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block013_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block014_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block015_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block016_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block017_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block018_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block019_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block020_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block021_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block022_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block023_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block024_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block025_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block026_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block027_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block028_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block029_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block030_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block031_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block032_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block033_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block034_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block035_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block036_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block037_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block038_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block039_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block040_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block041_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block042_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block043_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block044_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block045_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block046_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block047_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block048_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block049_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block050_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block051_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block052_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block053_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block054_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block055_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block056_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block057_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block058_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block059_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block060_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block061_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block062_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block063_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block064_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block065_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block066_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block067_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Block068_checked

/-- The checked finite certificate for representative 239. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative239 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative239_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative239Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative239_checked

/-- Escalation code for representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (9, 7, 16)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![-1, -3, -2, 1], 0), (![-1, -5, -4, 1], 0), (![0, 0, 0, 2], 0),
          (![-2, -6, -4, 2], 0), (![1, -8, -5, 1], 0), (![0, -10, -5, 1], 0),
          (![0, 0, 0, 3], 0), (![3, -10, -4, 1], 0), (![3, -9, -7, 1], 0),
          (![-3, -9, -6, 3], 0), (![-2, -10, -8, 2], 0), (![0, 0, 0, 4], 0),
          (![2, -11, -9, 1], 0), (![-1, -15, -9, 1], 0), (![0, -12, -10, 1], 0),
          (![2, -10, -10, 1], 0), (![1, -9, -10, 1], 0), (![0, -17, -10, 1], 0),
          (![-4, -12, -8, 4], 0), (![2, -16, -10, 2], 0), (![6, -9, -10, 1], 0),
          (![1, -17, -12, 1], 0), (![-1, -18, -12, 1], 0), (![3, -18, -12, 1], 0),
          (![-3, -15, -12, 3], 0), (![0, -19, -13, 1], 0), (![0, -20, -10, 2], 0),
          (![0, 0, 0, 6], 0), (![-1, -17, -14, 1], 0), (![3, -17, -14, 1], 0),
          (![4, -8, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -22, -14, 1], 0), (![0, -23, -13, 1], 0), (![2, -20, -15, 1], 0),
          (![6, -20, -8, 2], 0), (![6, -18, -14, 2], 0), (![1, -23, -15, 1], 0),
          (![1, -21, -16, 1], 0), (![0, 0, 0, 7], 0), (![1, -16, -16, 1], 0),
          (![2, -25, -15, 1], 0), (![6, -21, -16, 1], 0), (![-6, -18, -12, 6], 0),
          (![-4, -20, -16, 4], 0), (![3, -23, -17, 1], 0), (![3, -24, -15, 3], 0),
          (![7, -26, -14, 1], 0), (![0, -24, -18, 1], 0), (![2, -23, -18, 1], 0),
          (![2, -19, -18, 1], 0), (![0, 0, 0, 8], 0), (![4, -22, -18, 2], 0),
          (![5, -19, -18, 1], 0), (![0, -26, -19, 1], 0), (![-1, -30, -14, 1], 0),
          (![4, -16, -18, 1], 0), (![3, -27, -19, 1], 0), (![-7, -21, -14, 7], 0),
          (![-2, -30, -18, 2], 0), (![0, -24, -20, 2], 0), (![0, -30, -15, 3], 0),
          (![1, -29, -20, 1], 0), (![0, -20, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 9], 0), (![1, -19, -20, 1], 0), (![6, -29, -20, 1], 0),
          (![4, -20, -20, 2], 0), (![2, -18, -20, 2], 0), (![0, -17, -20, 1], 0),
          (![1, -33, -20, 1], 0), (![5, -32, -20, 1], 0), (![15, -18, -18, 1], 0),
          (![1, -25, -22, 1], 0), (![-1, -23, -22, 1], 0), (![0, -34, -20, 2], 0),
          (![-8, -24, -16, 8], 0), (![-1, -33, -22, 1], 0), (![0, -29, -23, 1], 0),
          (![9, -30, -12, 3], 0), (![1, -20, -22, 1], 0), (![3, -31, -23, 1], 0),
          (![9, -27, -21, 3], 0), (![4, -32, -20, 4], 0), (![12, -18, -20, 2], 0),
          (![5, -33, -23, 1], 0), (![-1, -27, -24, 1], 0), (![3, -30, -24, 1], 0),
          (![2, -26, -24, 1], 0), (![-1, -25, -24, 1], 0), (![3, -25, -24, 1], 0),
          (![2, -34, -24, 2], 0), (![-2, -36, -24, 2], 0), (![0, -32, -25, 1], 0),
          (![1, -34, -25, 1], 0), (![-1, -22, -24, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 11], 0), (![-9, -27, -18, 9], 0), (![0, -37, -25, 1], 0),
          (![6, -36, -24, 2], 0), (![-6, -30, -24, 6], 0), (![1, -31, -26, 1], 0),
          (![9, -37, -24, 1], 0), (![1, -36, -26, 1], 0), (![4, -40, -24, 1], 0),
          (![6, -31, -26, 1], 0), (![2, -40, -25, 1], 0), (![0, -38, -26, 2], 0),
          (![0, -40, -20, 4], 0), (![1, -35, -27, 1], 0), (![1, -37, -27, 1], 0),
          (![6, -26, -26, 1], 0), (![19, -34, -22, 1], 0), (![-1, -39, -27, 1], 0),
          (![3, -39, -27, 1], 0), (![0, 0, 0, 12], 0), (![-2, -34, -28, 2], 0),
          (![0, -33, -28, 1], 0), (![6, -33, -27, 3], 0), (![2, -38, -28, 1], 0),
          (![18, -38, -22, 1], 0), (![4, -31, -28, 1], 0), (![-1, -41, -28, 1], 0),
          (![6, -34, -28, 2], 0), (![8, -16, -24, 2], 0), (![-1, -37, -29, 1], 0),
          (![3, -37, -29, 1], 0), (![5, -28, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -26, -28, 1], 0), (![0, -41, -29, 1], 0), (![-1, -42, -29, 1], 0),
          (![-2, -44, -28, 2], 0), (![0, -46, -26, 2], 0), (![-3, -45, -27, 3], 0),
          (![0, -35, -30, 1], 0), (![0, 0, 0, 13], 0), (![0, -36, -30, 3], 0),
          (![-7, -35, -28, 7], 0), (![6, -39, -30, 1], 0), (![4, -40, -30, 2], 0),
          (![12, -40, -16, 4], 0), (![6, -33, -30, 1], 0), (![13, -44, -27, 1], 0),
          (![2, -30, -30, 1], 0), (![0, -48, -28, 1], 0), (![-11, -33, -22, 11], 0),
          (![5, -45, -30, 1], 0), (![12, -36, -28, 4], 0), (![2, -46, -30, 2], 0),
          (![0, -47, -30, 1], 0), (![0, -27, -30, 1], 0), (![6, -30, -30, 3], 0),
          (![-1, -38, -32, 1], 0), (![9, -47, -29, 1], 0), (![3, -27, -30, 3], 0),
          (![2, -42, -32, 2], 0), (![0, 0, 0, 14], 0), (![1, -45, -32, 1], 0),
          (![2, -25, -30, 1], 0), (![3, -34, -32, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -50, -30, 1], 0), (![1, -47, -32, 1], 0), (![0, -43, -33, 1], 0),
          (![2, -32, -32, 2], 0), (![4, -50, -30, 2], 0), (![6, -47, -32, 1], 0),
          (![5, -44, -33, 1], 0), (![7, -18, -28, 1], 0), (![0, -52, -30, 1], 0),
          (![0, -51, -30, 3], 0), (![2, -48, -33, 1], 0), (![12, -42, -32, 2], 0),
          (![-12, -36, -24, 12], 0), (![-1, -45, -34, 1], 0), (![3, -45, -34, 1], 0),
          (![2, -46, -34, 1], 0), (![1, -52, -32, 1], 0), (![3, -47, -34, 1], 0),
          (![4, -37, -34, 1], 0), (![-8, -40, -32, 8], 0), (![6, -46, -34, 2], 0),
          (![14, -41, -33, 1], 0), (![0, -45, -35, 1], 0), (![3, -50, -34, 1], 0),
          (![10, -46, -34, 1], 0), (![2, -47, -35, 1], 0), (![6, -44, -35, 1], 0),
          (![6, -48, -30, 6], 0), (![14, -52, -28, 2], 0), (![0, -50, -35, 1], 0),
          (![18, -27, -30, 3], 0), (![4, -32, -34, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -36, -34, 1], 0), (![10, -45, -35, 1], 0), (![2, -52, -35, 1], 0),
          (![0, -48, -36, 2], 0), (![4, -46, -36, 2], 0), (![1, -53, -35, 1], 0),
          (![12, -47, -35, 1], 0), (![8, -24, -32, 1], 0), (![14, -50, -34, 1], 0),
          (![6, -53, -35, 1], 0), (![-13, -39, -26, 13], 0), (![4, -38, -36, 2], 0),
          (![0, 0, 0, 16], 0), (![3, -51, -36, 3], 0), (![1, -50, -37, 1], 0),
          (![3, -58, -32, 1], 0), (![-3, -54, -36, 3], 0), (![7, -55, -35, 1], 0),
          (![6, -50, -37, 1], 0), (![8, -44, -36, 4], 0), (![10, -38, -36, 2], 0),
          (![3, -53, -37, 1], 0), (![5, -57, -35, 1], 0), (![-1, -46, -38, 1], 0),
          (![0, -44, -38, 1], 0), (![-1, -51, -38, 1], 0), (![2, -43, -38, 1], 0),
          (![0, -52, -38, 2], 0), (![-2, -60, -28, 2], 0), (![-1, -41, -38, 1], 0),
          (![3, -41, -38, 1], 0), (![9, -54, -36, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -60, -34, 1], 0), (![6, -59, -35, 1], 0), (![-9, -45, -36, 9], 0),
          (![8, -32, -36, 2], 0), (![6, -54, -38, 2], 0), (![4, -50, -39, 1], 0),
          (![4, -52, -39, 1], 0), (![0, 0, 0, 17], 0), (![10, -54, -38, 1], 0),
          (![-1, -55, -39, 1], 0), (![3, -55, -39, 1], 0), (![-14, -42, -28, 14], 0),
          (![-4, -60, -36, 4], 0), (![9, -52, -39, 1], 0), (![1, -49, -40, 1], 0),
          (![0, -52, -40, 1], 0), (![24, -32, -34, 1], 0), (![0, -57, -39, 3], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Witnesses :
    Fin 8 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block007Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative240_checked :
    ∀ b : Fin 8,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Block007_checked

/-- The checked finite certificate for representative 240. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative240 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative240_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative240Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative240_checked

/-- Escalation code for representative 241. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (9, 8, 14)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative241_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 241. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -1, -1, 1], 0), (![0, 0, -1, 1], 0), (![-1, -6, -3, 1], 0),
          (![-2, -2, -2, 2], 0), (![0, 0, -2, 2], 0), (![-1, -4, -5, 1], 0),
          (![0, -10, -5, 1], 0), (![-3, -3, -3, 3], 0), (![-1, -11, -7, 1], 0),
          (![-1, -6, -7, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 241. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative241_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Block000_checked

/-- The checked finite certificate for representative 241. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative241 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative241_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative241Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative241_checked

/-- Escalation code for representative 242. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 2, 19)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative242_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 242. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -1, -1, 1], 0), (![-1, -1, -2, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 242. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative242_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Block000_checked

/-- The checked finite certificate for representative 242. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative242 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative242_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative242Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative242_checked

/-- Escalation code for representative 243. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 2, 20)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative243_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 243. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 1, -1, 1], 0), (![-1, -2, -2, 1], 0), (![1, -1, -3, 1], 0),
          (![0, 2, -2, 2], 0), (![-2, -4, -4, 2], 0), (![1, -5, -5, 1], 0),
          (![-1, -1, -5, 1], 0), (![0, 3, -3, 3], 0), (![-2, -9, -7, 1], 0),
          (![-1, -5, -7, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 243. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative243_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Block000_checked

/-- The checked finite certificate for representative 243. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative243 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative243_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative243Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative243_checked

/-- Escalation code for representative 244. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 2, 21)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative244_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 244. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -1, -2, 1], 0), (![-1, -2, -1, 1], 0), (![-1, -4, -4, 1], 0),
          (![-4, -2, -4, 2], 0), (![-2, -4, -2, 2], 0), (![0, -7, -5, 1], 0),
          (![6, -3, -3, 1], 0), (![-6, -3, -6, 3], 0), (![4, -7, -6, 1], 0),
          (![3, -9, -6, 1], 0), (![-3, -6, -3, 3], 0), (![-2, -8, -8, 2], 0),
          (![-8, -4, -8, 4], 0), (![-1, -8, -9, 1], 0), (![7, -10, -6, 1], 0),
          (![0, -6, -9, 1], 0), (![2, -11, -10, 1], 0), (![4, -13, -9, 1], 0),
          (![-2, -13, -11, 1], 0), (![-4, -8, -4, 4], 0), (![0, -14, -10, 2], 0),
          (![2, -15, -11, 1], 0), (![4, -15, -11, 1], 0), (![-2, -16, -12, 1], 0),
          (![2, -18, -9, 1], 0), (![-3, -12, -12, 3], 0), (![-2, -17, -13, 1], 0),
          (![12, -6, -6, 2], 0), (![-12, -6, -12, 6], 0), (![0, -19, -13, 1], 0),
          (![-1, -18, -14, 1], 0), (![6, -14, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 244. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -19, -14, 1], 0), (![3, -21, -12, 1], 0), (![-1, -16, -15, 1], 0),
          (![8, -14, -12, 2], 0), (![6, -18, -12, 2], 0), (![7, -18, -14, 1], 0),
          (![1, -22, -15, 1], 0), (![-14, -7, -14, 7], 0), (![2, -20, -16, 1], 0),
          (![-1, -22, -16, 1], 0), (![5, -12, -15, 1], 0), (![-6, -12, -6, 6], 0),
          (![-4, -16, -16, 4], 0), (![1, -4, -13, 1], 0), (![0, -21, -15, 3], 0),
          (![2, -25, -16, 1], 0), (![4, -25, -16, 1], 0), (![9, -20, -16, 1], 0),
          (![1, -23, -18, 1], 0), (![-16, -8, -16, 8], 0), (![-2, -16, -18, 2], 0),
          (![7, -26, -15, 1], 0), (![5, -24, -18, 1], 0), (![-1, -23, -19, 1], 0),
          (![-1, -19, -19, 1], 0), (![3, -27, -18, 1], 0), (![-7, -14, -7, 7], 0),
          (![14, -20, -12, 2], 0), (![0, -12, -18, 2], 0), (![18, -9, -9, 3], 0),
          (![10, -7, -15, 1], 0), (![0, -27, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 244. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, -9, -18, 9], 0), (![5, -25, -20, 1], 0), (![5, -27, -20, 1], 0),
          (![4, -22, -20, 2], 0), (![8, -26, -18, 2], 0), (![2, -27, -21, 1], 0),
          (![-1, -20, -21, 1], 0), (![4, -22, -21, 1], 0), (![2, -30, -21, 1], 0),
          (![1, -32, -20, 1], 0), (![7, -22, -21, 1], 0), (![-4, -26, -22, 2], 0),
          (![-8, -16, -8, 8], 0), (![7, -20, -21, 1], 0), (![10, -31, -19, 1], 0),
          (![12, -21, -18, 3], 0), (![0, -28, -23, 1], 0), (![-2, -25, -23, 1], 0),
          (![9, -27, -18, 3], 0), (![0, -28, -20, 4], 0), (![4, -30, -22, 2], 0),
          (![2, -35, -21, 1], 0), (![3, -22, -23, 1], 0), (![5, -23, -23, 1], 0),
          (![0, -31, -24, 1], 0), (![1, -31, -24, 1], 0), (![-1, -33, -24, 1], 0),
          (![8, -30, -22, 2], 0), (![-4, -32, -24, 2], 0), (![-1, -12, -21, 1], 0),
          (![1, -18, -23, 1], 0), (![-1, -31, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 244. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, -11, -22, 11], 0), (![-9, -18, -9, 9], 0), (![0, -25, -25, 1], 0),
          (![4, -36, -18, 2], 0), (![-6, -24, -24, 6], 0), (![-1, -36, -25, 1], 0),
          (![-1, -32, -26, 1], 0), (![-2, -33, -26, 1], 0), (![0, -22, -25, 1], 0),
          (![-1, -35, -26, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 244. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Witnesses :
    Fin 4 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block003Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative244_checked :
    ∀ b : Fin 4,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Block003_checked

/-- The checked finite certificate for representative 244. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative244 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative244_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative244Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative244_checked

/-- Escalation code for representative 245. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 2, 22)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative245_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 245. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -2, -2, 1], 0), (![1, -1, -1, 1], 0), (![-1, -5, -4, 1], 0),
          (![-4, -4, -4, 2], 0), (![2, -2, -2, 2], 0), (![0, -2, -5, 1], 0),
          (![-1, -9, -6, 1], 0), (![-6, -6, -6, 3], 0), (![4, -8, -6, 1], 0),
          (![0, -4, -7, 1], 0), (![3, -3, -3, 3], 0), (![-2, -10, -8, 2], 0),
          (![-8, -8, -8, 4], 0), (![-1, -7, -9, 1], 0), (![-1, -11, -10, 1], 0),
          (![0, -12, -10, 1], 0), (![2, -5, -9, 1], 0), (![-2, -4, -9, 1], 0),
          (![1, -11, -11, 1], 0), (![4, -4, -4, 4], 0), (![0, -4, -10, 2], 0),
          (![4, -14, -11, 1], 0), (![-2, -18, -9, 1], 0), (![-2, -17, -12, 1], 0),
          (![0, -18, -12, 1], 0), (![-3, -15, -12, 3], 0), (![1, -19, -12, 1], 0),
          (![-2, -18, -12, 2], 0), (![-12, -12, -12, 6], 0), (![-1, -17, -14, 1], 0),
          (![1, -21, -11, 1], 0), (![-2, -21, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 245. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -20, -14, 1], 0), (![3, -21, -13, 1], 0), (![0, -20, -15, 1], 0),
          (![8, -16, -12, 2], 0), (![0, -8, -14, 2], 0), (![0, -22, -15, 1], 0),
          (![3, -23, -14, 1], 0), (![-14, -14, -14, 7], 0), (![4, -19, -16, 1], 0),
          (![-1, -23, -16, 1], 0), (![-2, -20, -17, 1], 0), (![6, -6, -6, 6], 0),
          (![-4, -20, -16, 4], 0), (![1, -23, -17, 1], 0), (![0, -6, -15, 3], 0),
          (![-2, -25, -17, 1], 0), (![1, -14, -17, 1], 0), (![3, -25, -17, 1], 0),
          (![1, -13, -17, 1], 0), (![-16, -16, -16, 8], 0), (![-2, -14, -18, 2], 0),
          (![3, -27, -17, 1], 0), (![-1, -25, -19, 1], 0), (![-2, -19, -19, 1], 0),
          (![0, -29, -17, 1], 0), (![-1, -27, -19, 1], 0), (![7, -7, -7, 7], 0),
          (![-2, -22, -20, 2], 0), (![0, -24, -20, 2], 0), (![-3, -27, -18, 3], 0),
          (![3, -29, -19, 1], 0), (![4, -26, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 245. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, -18, -18, 9], 0), (![5, -27, -20, 1], 0), (![2, -24, -21, 1], 0),
          (![4, -10, -18, 2], 0), (![-4, -8, -18, 2], 0), (![3, -13, -19, 1], 0),
          (![-1, -19, -21, 1], 0), (![4, -29, -21, 1], 0), (![0, -28, -22, 1], 0),
          (![1, -28, -22, 1], 0), (![7, -29, -21, 1], 0), (![2, -22, -22, 2], 0),
          (![8, -8, -8, 8], 0), (![5, -29, -22, 1], 0), (![-2, -26, -23, 1], 0),
          (![12, -24, -18, 3], 0), (![-2, -31, -23, 1], 0), (![11, -21, -21, 1], 0),
          (![0, -12, -21, 3], 0), (![0, -8, -20, 4], 0), (![8, -28, -22, 2], 0),
          (![2, -14, -21, 1], 0), (![3, -21, -23, 1], 0), (![2, -30, -24, 1], 0),
          (![-2, -33, -24, 1], 0), (![10, -16, -21, 1], 0), (![3, -33, -24, 1], 0),
          (![-4, -36, -18, 2], 0), (![-4, -34, -24, 2], 0), (![-1, -31, -25, 1], 0),
          (![1, -27, -25, 1], 0), (![-1, -26, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 245. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, -22, -22, 11], 0), (![9, -9, -9, 9], 0), (![6, -32, -25, 1], 0),
          (![0, -36, -24, 2], 0), (![-6, -30, -24, 6], 0), (![-1, -33, -26, 1], 0),
          (![0, -22, -25, 1], 0), (![2, -34, -26, 1], 0), (![0, -36, -26, 1], 0),
          (![1, -36, -26, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 245. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Witnesses :
    Fin 4 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block003Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative245_checked :
    ∀ b : Fin 4,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Block003_checked

/-- The checked finite certificate for representative 245. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative245 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative245_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative245Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative245_checked

/-- Escalation code for representative 246. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 2, 23)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative246_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 246. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -1, -2, 1], 0), (![-2, -3, -3, 1], 0), (![1, -4, -4, 1], 0),
          (![0, -2, -4, 2], 0), (![-4, -6, -6, 2], 0), (![1, -2, -5, 1], 0),
          (![-1, -8, -7, 1], 0), (![0, -3, -6, 3], 0), (![-2, -9, -8, 1], 0),
          (![-1, -10, -8, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 246. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative246_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Block000_checked

/-- The checked finite certificate for representative 246. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative246 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative246_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative246Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative246_checked

/-- Escalation code for representative 247. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 2, 24)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative247_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 247. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -2, -2, 1], 0), (![-1, -1, -3, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 247. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative247_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Block000_checked

/-- The checked finite certificate for representative 247. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative247 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative247_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative247Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative247_checked

/-- Escalation code for representative 248. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 16)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative248_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 248. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, 0, -1, 1], 0), (![0, -1, -1, 1], 0), (![-1, -4, -2, 1], 0),
          (![-2, 0, -2, 2], 0), (![0, -2, -2, 2], 0), (![-2, -1, -4, 1], 0),
          (![3, -6, -4, 1], 0), (![-3, 0, -3, 3], 0), (![0, -4, -6, 1], 0),
          (![0, -9, -6, 1], 0), (![0, -3, -3, 3], 0), (![-2, -8, -4, 2], 0),
          (![-4, 0, -4, 4], 0), (![-2, -12, -7, 1], 0), (![-2, -5, -8, 1], 0),
          (![3, -12, -7, 1], 0), (![1, -12, -9, 1], 0), (![0, -13, -9, 1], 0),
          (![-1, -12, -10, 1], 0), (![0, -4, -4, 4], 0), (![-4, -2, -8, 2], 0),
          (![0, -15, -10, 1], 0), (![0, -14, -11, 1], 0), (![-1, -15, -11, 1], 0),
          (![1, -16, -11, 1], 0), (![-3, -12, -6, 3], 0), (![-1, -16, -12, 1], 0),
          (![6, -12, -8, 2], 0), (![-6, 0, -6, 6], 0), (![0, -19, -11, 1], 0),
          (![2, -9, -12, 1], 0), (![-2, -8, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 248. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -19, -11, 1], 0), (![-2, -7, -12, 1], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 248. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Witnesses :
    Fin 2 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block001Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative248_checked :
    ∀ b : Fin 2,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Block001_checked

/-- The checked finite certificate for representative 248. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative248 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative248_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative248Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative248_checked

/-- Escalation code for representative 249. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 17)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative249_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 249. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -1, -1, 1], 0), (![1, 0, 0, 1], 0), (![-1, -4, -3, 1], 0),
          (![-4, -2, -2, 2], 0), (![2, 0, 0, 2], 0), (![0, -1, -4, 1], 0),
          (![-1, -8, -5, 1], 0), (![-6, -3, -3, 3], 0), (![4, -7, -5, 1], 0),
          (![0, -3, -6, 1], 0), (![3, 0, 0, 3], 0), (![-2, -8, -6, 2], 0),
          (![-8, -4, -4, 4], 0), (![-1, -6, -8, 1], 0), (![-1, -10, -9, 1], 0),
          (![0, -11, -9, 1], 0), (![2, -4, -8, 1], 0), (![-2, -3, -8, 1], 0),
          (![1, -10, -10, 1], 0), (![4, 0, 0, 4], 0), (![0, -2, -8, 2], 0),
          (![4, -13, -10, 1], 0), (![-2, -17, -8, 1], 0), (![-2, -16, -11, 1], 0),
          (![0, -17, -11, 1], 0), (![-3, -12, -9, 3], 0), (![1, -18, -11, 1], 0),
          (![-2, -16, -10, 2], 0), (![-12, -6, -6, 6], 0), (![-1, -16, -13, 1], 0),
          (![1, -20, -10, 1], 0), (![-2, -20, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 249. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -19, -13, 1], 0), (![3, -20, -12, 1], 0), (![0, -19, -14, 1], 0),
          (![8, -14, -10, 2], 0), (![0, -6, -12, 2], 0), (![0, -21, -14, 1], 0),
          (![3, -22, -13, 1], 0), (![-14, -7, -7, 7], 0), (![4, -18, -15, 1], 0),
          (![-1, -22, -15, 1], 0), (![-2, -19, -16, 1], 0), (![6, 0, 0, 6], 0),
          (![-4, -16, -12, 4], 0), (![1, -22, -16, 1], 0), (![0, -3, -12, 3], 0),
          (![-2, -24, -16, 1], 0), (![1, -13, -16, 1], 0), (![3, -24, -16, 1], 0),
          (![1, -12, -16, 1], 0), (![-16, -8, -8, 8], 0), (![-2, -12, -16, 2], 0),
          (![3, -26, -16, 1], 0), (![-1, -24, -18, 1], 0), (![-2, -18, -18, 1], 0),
          (![0, -28, -16, 1], 0), (![-1, -26, -18, 1], 0), (![7, 0, 0, 7], 0),
          (![-2, -20, -18, 2], 0), (![0, -22, -18, 2], 0), (![-3, -24, -15, 3], 0),
          (![3, -28, -18, 1], 0), (![4, -25, -19, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 249. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, -9, -9, 9], 0), (![5, -26, -19, 1], 0), (![2, -23, -20, 1], 0),
          (![4, -8, -16, 2], 0), (![-4, -6, -16, 2], 0), (![3, -12, -18, 1], 0),
          (![-1, -18, -20, 1], 0), (![4, -28, -20, 1], 0), (![0, -27, -21, 1], 0),
          (![1, -27, -21, 1], 0), (![7, -28, -20, 1], 0), (![2, -20, -20, 2], 0),
          (![8, 0, 0, 8], 0), (![5, -28, -21, 1], 0), (![-2, -25, -22, 1], 0),
          (![12, -21, -15, 3], 0), (![-2, -30, -22, 1], 0), (![11, -20, -20, 1], 0),
          (![0, -9, -18, 3], 0), (![0, -4, -16, 4], 0), (![8, -26, -20, 2], 0),
          (![2, -13, -20, 1], 0), (![3, -20, -22, 1], 0), (![2, -29, -23, 1], 0),
          (![-2, -32, -23, 1], 0), (![10, -15, -20, 1], 0), (![3, -32, -23, 1], 0),
          (![-4, -34, -16, 2], 0), (![-4, -32, -22, 2], 0), (![-1, -30, -24, 1], 0),
          (![1, -26, -24, 1], 0), (![-1, -25, -24, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 249. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, -11, -11, 11], 0), (![9, 0, 0, 9], 0), (![6, -31, -24, 1], 0),
          (![0, -34, -22, 2], 0), (![-6, -24, -18, 6], 0), (![-1, -32, -25, 1], 0),
          (![0, -21, -24, 1], 0), (![2, -33, -25, 1], 0), (![0, -35, -25, 1], 0),
          (![1, -35, -25, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 249. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Witnesses :
    Fin 4 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block003Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative249_checked :
    ∀ b : Fin 4,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Block003_checked

/-- The checked finite certificate for representative 249. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative249 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative249_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative249Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative249_checked

/-- Escalation code for representative 250. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 18)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative250_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 250. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -1, -1, 1], 0), (![-2, -1, -2, 1], 0), (![0, -4, -3, 1], 0),
          (![-2, -2, -2, 2], 0), (![-4, -2, -4, 2], 0), (![0, -5, -5, 1], 0),
          (![-2, -7, -6, 1], 0), (![-3, -3, -3, 3], 0), (![2, -4, -6, 1], 0),
          (![-2, -9, -7, 1], 0), (![-6, -3, -6, 3], 0), (![0, -8, -6, 2], 0),
          (![-4, -4, -4, 4], 0), (![1, -6, -8, 1], 0), (![2, -5, -8, 1], 0),
          (![0, -4, -8, 1], 0), (![7, -11, -6, 1], 0), (![-1, -12, -10, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 250. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative250_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Block000_checked

/-- The checked finite certificate for representative 250. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative250 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative250_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative250Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative250_checked

/-- Escalation code for representative 251. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 19)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative251_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 251. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, -1, 1], 0), (![-1, -2, -2, 1], 0), (![-1, 2, -2, 1], 0),
          (![0, 0, -2, 2], 0), (![-2, -4, -4, 2], 0), (![-1, -7, -5, 1], 0),
          (![-1, -8, -6, 1], 0), (![0, 0, -3, 3], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 251. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative251_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Block000_checked

/-- The checked finite certificate for representative 251. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative251 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative251_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative251Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative251_checked

/-- Escalation code for representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 20)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, 3, 0, 1], 0), (![-1, 0, -2, 1], 0), (![-2, -3, -4, 1], 0),
          (![-2, 6, 0, 2], 0), (![-2, 0, -4, 2], 0), (![2, -1, -4, 1], 0),
          (![2, -8, -5, 1], 0), (![-3, 9, 0, 3], 0), (![-1, -10, -7, 1], 0),
          (![6, -5, -5, 1], 0), (![-3, 0, -6, 3], 0), (![-4, -6, -8, 2], 0),
          (![-4, 12, 0, 4], 0), (![-2, -12, -9, 1], 0), (![0, -14, -7, 1], 0),
          (![-1, -14, -9, 1], 0), (![2, -12, -10, 1], 0), (![-1, -8, -10, 1], 0),
          (![4, -13, -10, 1], 0), (![-4, 0, -8, 4], 0), (![4, -2, -8, 2], 0),
          (![4, -7, -10, 1], 0), (![1, -14, -12, 1], 0), (![0, -16, -12, 1], 0),
          (![7, -7, -10, 1], 0), (![-6, -9, -12, 3], 0), (![0, -17, -13, 1], 0),
          (![4, -16, -10, 2], 0), (![-6, 18, 0, 6], 0), (![-1, -2, -10, 1], 0),
          (![-1, -14, -14, 1], 0), (![-1, -19, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -12, -14, 1], 0), (![10, -5, -10, 1], 0), (![2, -21, -14, 1], 0),
          (![-2, -20, -14, 2], 0), (![12, -10, -10, 2], 0), (![4, -18, -15, 1], 0),
          (![2, -22, -15, 1], 0), (![-7, 21, 0, 7], 0), (![7, -18, -15, 1], 0),
          (![-2, -15, -16, 1], 0), (![3, -8, -14, 1], 0), (![-6, 0, -12, 6], 0),
          (![-8, -12, -16, 4], 0), (![2, -20, -17, 1], 0), (![6, -3, -12, 3], 0),
          (![1, -24, -17, 1], 0), (![-1, -27, -15, 1], 0), (![-2, -21, -18, 1], 0),
          (![4, -25, -17, 1], 0), (![-8, 24, 0, 8], 0), (![-4, -24, -18, 2], 0),
          (![5, -22, -18, 1], 0), (![-2, -23, -19, 1], 0), (![-1, -24, -19, 1], 0),
          (![-1, -26, -19, 1], 0), (![1, -28, -18, 1], 0), (![-7, 0, -14, 7], 0),
          (![0, -28, -14, 2], 0), (![-2, -28, -18, 2], 0), (![6, -24, -15, 3], 0),
          (![2, -29, -19, 1], 0), (![0, -20, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-9, 27, 0, 9], 0), (![4, -27, -20, 1], 0), (![-2, -25, -21, 1], 0),
          (![4, -24, -20, 2], 0), (![-2, -16, -20, 2], 0), (![2, -17, -20, 1], 0),
          (![-2, -30, -21, 1], 0), (![3, -32, -19, 1], 0), (![3, -30, -21, 1], 0),
          (![0, -15, -20, 1], 0), (![0, -29, -22, 1], 0), (![8, -26, -20, 2], 0),
          (![-8, 0, -16, 8], 0), (![0, -31, -22, 1], 0), (![8, -30, -21, 1], 0),
          (![-3, -30, -21, 3], 0), (![1, -28, -23, 1], 0), (![0, -35, -20, 1], 0),
          (![18, -15, -15, 3], 0), (![8, -4, -16, 4], 0), (![8, -14, -20, 2], 0),
          (![0, -33, -23, 1], 0), (![-2, -34, -23, 1], 0), (![-2, -28, -24, 1], 0),
          (![-2, -32, -24, 1], 0), (![2, -31, -24, 1], 0), (![-1, -24, -24, 1], 0),
          (![2, -28, -24, 2], 0), (![0, -32, -24, 2], 0), (![10, -19, -22, 1], 0),
          (![0, -30, -25, 1], 0), (![-1, -32, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-11, 33, 0, 11], 0), (![-9, 0, -18, 9], 0), (![0, -35, -25, 1], 0),
          (![14, -14, -20, 2], 0), (![-12, -18, -24, 6], 0), (![9, -34, -24, 1], 0),
          (![3, -38, -24, 1], 0), (![7, -21, -24, 1], 0), (![-1, -38, -25, 1], 0),
          (![4, -37, -25, 1], 0), (![4, -39, -24, 1], 0), (![0, -34, -26, 2], 0),
          (![8, -32, -20, 4], 0), (![-2, -17, -24, 1], 0), (![0, -34, -27, 1], 0),
          (![-1, -35, -27, 1], 0), (![1, -36, -27, 1], 0), (![-1, -16, -24, 1], 0),
          (![19, -20, -22, 1], 0), (![-12, 36, 0, 12], 0), (![-2, -4, -20, 2], 0),
          (![0, -39, -27, 1], 0), (![-6, -36, -27, 3], 0), (![-2, -36, -28, 1], 0),
          (![1, -37, -28, 1], 0), (![3, -36, -28, 1], 0), (![-2, -39, -28, 1], 0),
          (![-2, -28, -28, 2], 0), (![-2, -38, -28, 2], 0), (![5, -38, -28, 1], 0),
          (![-2, -41, -28, 1], 0), (![-1, -36, -29, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -41, -28, 1], 0), (![17, -8, -20, 1], 0), (![2, -39, -29, 1], 0),
          (![-4, -24, -28, 2], 0), (![20, -10, -20, 2], 0), (![0, -42, -21, 3], 0),
          (![-2, -42, -29, 1], 0), (![-13, 39, 0, 13], 0), (![-3, -42, -27, 3], 0),
          (![-14, -21, -28, 7], 0), (![-1, -32, -30, 1], 0), (![4, -42, -28, 2], 0),
          (![-4, -40, -28, 4], 0), (![-1, -42, -30, 1], 0), (![1, -30, -30, 1], 0),
          (![-1, -43, -30, 1], 0), (![13, -41, -28, 1], 0), (![-11, 0, -22, 11], 0),
          (![-1, -28, -30, 1], 0), (![24, -20, -20, 4], 0), (![8, -36, -30, 2], 0),
          (![4, -46, -29, 1], 0), (![2, -27, -30, 1], 0), (![6, -36, -30, 3], 0),
          (![9, -43, -30, 1], 0), (![6, -45, -30, 1], 0), (![-3, -24, -30, 3], 0),
          (![4, -44, -30, 2], 0), (![-14, 42, 0, 14], 0), (![4, -47, -30, 1], 0),
          (![1, -34, -32, 1], 0), (![0, -44, -32, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -45, -32, 1], 0), (![7, -40, -32, 1], 0), (![5, -44, -32, 1], 0),
          (![14, -36, -30, 2], 0), (![-4, -30, -32, 2], 0), (![0, -42, -33, 1], 0),
          (![-2, -44, -33, 1], 0), (![7, -45, -32, 1], 0), (![3, -44, -33, 1], 0),
          (![12, -39, -30, 3], 0), (![6, -43, -33, 1], 0), (![6, -16, -28, 2], 0),
          (![-12, 0, -24, 12], 0), (![7, -30, -32, 1], 0), (![-2, -43, -34, 1], 0),
          (![-1, -39, -34, 1], 0), (![2, -44, -34, 1], 0), (![-2, -37, -34, 1], 0),
          (![-1, -36, -34, 1], 0), (![-16, -24, -32, 8], 0), (![4, -40, -34, 2], 0),
          (![1, -26, -32, 1], 0), (![-1, -34, -34, 1], 0), (![11, -29, -32, 1], 0),
          (![-1, -43, -35, 1], 0), (![-2, -33, -34, 1], 0), (![4, -49, -34, 1], 0),
          (![12, -6, -24, 6], 0), (![2, -48, -34, 2], 0), (![2, -47, -35, 1], 0),
          (![12, -21, -30, 3], 0), (![7, -43, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -52, -34, 1], 0), (![8, -33, -34, 1], 0), (![3, -52, -34, 1], 0),
          (![-2, -54, -30, 2], 0), (![-4, -42, -36, 2], 0), (![10, -45, -35, 1], 0),
          (![6, -50, -35, 1], 0), (![-1, -52, -35, 1], 0), (![8, -52, -34, 1], 0),
          (![4, -29, -34, 1], 0), (![-13, 0, -26, 13], 0), (![8, -50, -34, 2], 0),
          (![-16, 48, 0, 16], 0), (![3, -42, -36, 3], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Witnesses :
    Fin 7 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block006Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative252_checked :
    ∀ b : Fin 7,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Block006_checked

/-- The checked finite certificate for representative 252. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative252 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative252_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative252Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative252_checked

/-- Escalation code for representative 253. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 21)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative253_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 253. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -2, -2, 1], 0), (![-2, -3, -2, 1], 0), (![0, -3, -4, 1], 0),
          (![-4, -4, -4, 2], 0), (![-4, -6, -4, 2], 0), (![-1, -8, -5, 1], 0),
          (![0, -9, -6, 1], 0), (![-6, -6, -6, 3], 0), (![2, -9, -7, 1], 0),
          (![-1, -11, -7, 1], 0), (![-6, -9, -6, 3], 0), (![0, -6, -8, 2], 0),
          (![-8, -8, -8, 4], 0), (![1, -12, -9, 1], 0), (![-1, -12, -10, 1], 0),
          (![-1, -13, -10, 1], 0), (![4, -14, -7, 1], 0), (![0, -15, -10, 1], 0),
          (![-1, -15, -11, 1], 0), (![-8, -12, -8, 4], 0), (![-2, -16, -10, 2], 0),
          (![-2, -13, -12, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 253. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative253_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Block000_checked

/-- The checked finite certificate for representative 253. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative253 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative253_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative253Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative253_checked

/-- Escalation code for representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 22)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative254_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, 0, -2, 1], 0), (![-2, -3, -3, 1], 0), (![1, -4, -4, 1], 0),
          (![-4, 0, -4, 2], 0), (![-4, -6, -6, 2], 0), (![0, -7, -6, 1], 0),
          (![0, -3, -6, 1], 0), (![-6, 0, -6, 3], 0), (![-2, -8, -8, 1], 0),
          (![-2, -7, -8, 1], 0), (![-6, -9, -9, 3], 0), (![2, -8, -8, 2], 0),
          (![-8, 0, -8, 4], 0), (![-1, -14, -8, 1], 0), (![1, -10, -10, 1], 0),
          (![2, -12, -10, 1], 0), (![-1, -7, -10, 1], 0), (![-2, -14, -11, 1], 0),
          (![-2, -16, -11, 1], 0), (![-8, -12, -12, 4], 0), (![0, -14, -12, 2], 0),
          (![-1, -18, -10, 1], 0), (![10, -11, -9, 1], 0), (![7, -7, -10, 1], 0),
          (![-1, -3, -10, 1], 0), (![3, -12, -12, 3], 0), (![4, -16, -13, 1], 0),
          (![0, -6, -12, 2], 0), (![-12, 0, -12, 6], 0), (![0, -19, -14, 1], 0),
          (![4, -15, -14, 1], 0), (![2, -20, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -11, -14, 1], 0), (![0, -20, -15, 1], 0), (![4, -18, -15, 1], 0),
          (![-4, -16, -16, 2], 0), (![-4, -14, -16, 2], 0), (![-2, -21, -16, 1], 0),
          (![1, -22, -16, 1], 0), (![-14, 0, -14, 7], 0), (![-2, -24, -16, 1], 0),
          (![-2, -20, -17, 1], 0), (![3, -24, -16, 1], 0), (![-12, -18, -18, 6], 0),
          (![4, -16, -16, 4], 0), (![-2, -25, -17, 1], 0), (![0, -21, -18, 3], 0),
          (![-1, -19, -18, 1], 0), (![2, -24, -18, 1], 0), (![-2, -17, -18, 1], 0),
          (![-1, -16, -18, 1], 0), (![-16, 0, -16, 8], 0), (![-2, -28, -16, 2], 0),
          (![8, -25, -17, 1], 0), (![-1, -14, -18, 1], 0), (![0, -8, -16, 1], 0),
          (![9, -19, -18, 1], 0), (![6, -24, -19, 1], 0), (![-14, -21, -21, 7], 0),
          (![2, -20, -20, 2], 0), (![4, -24, -20, 2], 0), (![0, -9, -18, 3], 0),
          (![-1, -18, -20, 1], 0), (![4, -28, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, 0, -18, 9], 0), (![0, -28, -21, 1], 0), (![7, -28, -20, 1], 0),
          (![-2, -14, -20, 2], 0), (![-4, -28, -22, 2], 0), (![-2, -31, -21, 1], 0),
          (![20, -11, -14, 1], 0), (![3, -31, -21, 1], 0), (![8, -32, -18, 1], 0),
          (![11, -20, -20, 1], 0), (![6, -15, -20, 1], 0), (![-4, -32, -22, 2], 0),
          (![-16, -24, -24, 8], 0), (![8, -31, -21, 1], 0), (![6, -33, -21, 1], 0),
          (![-6, -24, -24, 3], 0), (![2, -12, -20, 1], 0), (![-2, -33, -23, 1], 0),
          (![-6, -21, -24, 3], 0), (![0, -28, -24, 4], 0), (![-2, -36, -20, 2], 0),
          (![1, -26, -24, 1], 0), (![2, -25, -24, 1], 0), (![0, -24, -24, 1], 0),
          (![14, -32, -20, 1], 0), (![6, -31, -24, 1], 0), (![0, -30, -25, 1], 0),
          (![20, -22, -18, 2], 0), (![14, -14, -20, 2], 0), (![2, -33, -25, 1], 0),
          (![0, -35, -25, 1], 0), (![1, -35, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, 0, -22, 11], 0), (![-18, -27, -27, 9], 0), (![-2, -29, -26, 1], 0),
          (![-2, -6, -20, 2], 0), (![6, -24, -24, 6], 0), (![0, -27, -26, 1], 0),
          (![8, -39, -21, 1], 0), (![6, -32, -26, 1], 0), (![5, -27, -26, 1], 0),
          (![6, -39, -24, 1], 0), (![-2, -35, -27, 1], 0), (![8, -32, -26, 2], 0),
          (![0, -12, -24, 4], 0), (![0, -23, -26, 1], 0), (![15, -34, -24, 1], 0),
          (![10, -28, -26, 1], 0), (![5, -23, -26, 1], 0), (![-2, -41, -26, 1], 0),
          (![-1, -36, -28, 1], 0), (![-24, 0, -24, 12], 0), (![0, -38, -28, 2], 0),
          (![1, -42, -26, 1], 0), (![-3, -42, -24, 3], 0), (![-2, -28, -28, 1], 0),
          (![1, -43, -26, 1], 0), (![-2, -27, -28, 1], 0), (![0, -36, -29, 1], 0),
          (![8, -30, -28, 2], 0), (![4, -40, -28, 2], 0), (![0, -39, -29, 1], 0),
          (![3, -42, -28, 1], 0), (![8, -28, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -41, -29, 1], 0), (![4, -40, -29, 1], 0), (![-1, -44, -28, 1], 0),
          (![2, -22, -28, 2], 0), (![0, -40, -30, 2], 0), (![3, -30, -30, 3], 0),
          (![13, -38, -28, 1], 0), (![-26, 0, -26, 13], 0), (![6, -36, -30, 3], 0),
          (![7, -28, -28, 7], 0), (![9, -24, -28, 1], 0), (![8, -36, -30, 2], 0),
          (![-8, -32, -32, 4], 0), (![4, -43, -30, 1], 0), (![7, -42, -30, 1], 0),
          (![2, -28, -30, 1], 0), (![-1, -27, -30, 1], 0), (![-22, -33, -33, 11], 0),
          (![-2, -44, -31, 1], 0), (![-8, -28, -32, 4], 0), (![-4, -42, -32, 2], 0),
          (![19, -34, -28, 1], 0), (![2, -47, -30, 1], 0), (![-3, -21, -30, 3], 0),
          (![19, -29, -28, 1], 0), (![-1, -48, -30, 1], 0), (![-6, -42, -33, 3], 0),
          (![2, -44, -32, 2], 0), (![-28, 0, -28, 14], 0), (![16, -35, -30, 1], 0),
          (![14, -43, -30, 1], 0), (![-1, -41, -33, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -17, -28, 1], 0), (![-2, -49, -31, 1], 0), (![2, -44, -33, 1], 0),
          (![-4, -48, -32, 2], 0), (![-4, -40, -34, 2], 0), (![5, -50, -30, 1], 0),
          (![-2, -47, -33, 1], 0), (![17, -43, -30, 1], 0), (![3, -47, -33, 1], 0),
          (![-6, -48, -33, 3], 0), (![1, -44, -34, 1], 0), (![6, -48, -32, 2], 0),
          (![-24, -36, -36, 12], 0), (![1, -46, -34, 1], 0), (![6, -39, -34, 1], 0),
          (![-1, -35, -34, 1], 0), (![11, -51, -29, 1], 0), (![5, -36, -34, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Witnesses :
    Fin 6 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block005Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative254_checked :
    ∀ b : Fin 6,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Block005_checked

/-- The checked finite certificate for representative 254. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative254 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative254_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative254Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative254_checked

/-- Escalation code for representative 255. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 23)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative255_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 255. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -2, -2, 1], 0), (![-2, 1, -2, 1], 0), (![1, 2, -2, 1], 0),
          (![0, -4, -4, 2], 0), (![-4, 2, -4, 2], 0), (![-1, -4, -6, 1], 0),
          (![1, -8, -7, 1], 0), (![0, -6, -6, 3], 0), (![1, -9, -8, 1], 0),
          (![0, -11, -8, 1], 0), (![-6, 3, -6, 3], 0), (![2, 4, -4, 2], 0),
          (![0, -8, -8, 4], 0), (![-1, -12, -10, 1], 0), (![-1, -8, -10, 1], 0),
          (![-2, 2, -6, 1], 0), (![0, -16, -8, 1], 0), (![2, -7, -10, 1], 0),
          (![4, -7, -10, 1], 0), (![-8, 4, -8, 4], 0), (![-2, -8, -12, 2], 0),
          (![0, -17, -12, 1], 0), (![-1, -15, -13, 1], 0), (![0, -16, -13, 1], 0),
          (![0, -8, -12, 1], 0), (![3, 6, -6, 3], 0), (![-2, -15, -14, 1], 0),
          (![2, -16, -14, 2], 0), (![0, -12, -12, 6], 0), (![1, -21, -13, 1], 0),
          (![-1, -18, -15, 1], 0), (![10, -12, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 255. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -10, -14, 1], 0), (![7, -20, -13, 1], 0), (![3, -10, -14, 1], 0),
          (![2, -18, -16, 2], 0), (![0, -22, -16, 2], 0), (![2, -21, -16, 1], 0),
          (![-1, -14, -16, 1], 0), (![0, -14, -14, 7], 0), (![0, -22, -17, 1], 0),
          (![1, -22, -17, 1], 0), (![7, -16, -16, 1], 0), (![-12, 6, -12, 6], 0),
          (![4, 8, -8, 4], 0), (![-1, -20, -18, 1], 0), (![-3, -12, -18, 3], 0),
          (![-1, -25, -18, 1], 0), (![0, -26, -18, 1], 0), (![1, -26, -18, 1], 0),
          (![6, -19, -18, 1], 0), (![0, -16, -16, 8], 0), (![-2, -24, -20, 2], 0),
          (![3, -25, -19, 1], 0), (![0, -29, -18, 1], 0), (![1, -29, -18, 1], 0),
          (![1, -25, -20, 1], 0), (![2, -23, -20, 1], 0), (![-14, 7, -14, 7], 0),
          (![-2, -16, -20, 2], 0), (![-4, 4, -12, 2], 0), (![3, -24, -21, 3], 0),
          (![1, -30, -20, 1], 0), (![-2, -28, -21, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 255. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -18, -18, 9], 0), (![3, -28, -21, 1], 0), (![-1, -32, -20, 1], 0),
          (![0, -32, -16, 2], 0), (![4, -14, -20, 2], 0), (![-2, -29, -22, 1], 0),
          (![3, -24, -22, 1], 0), (![0, -22, -22, 1], 0), (![9, -17, -20, 1], 0),
          (![6, -27, -22, 1], 0), (![5, -22, -22, 1], 0), (![8, -14, -20, 2], 0),
          (![-16, 8, -16, 8], 0), (![1, -31, -23, 1], 0), (![5, -29, -23, 1], 0),
          (![3, -27, -24, 3], 0), (![4, -12, -20, 1], 0), (![10, -23, -22, 1], 0),
          (![0, -33, -24, 3], 0), (![-4, -16, -24, 4], 0), (![0, -34, -24, 2], 0),
          (![5, -34, -23, 1], 0), (![1, -36, -23, 1], 0), (![1, -37, -22, 1], 0),
          (![0, -30, -25, 1], 0), (![-1, -32, -25, 1], 0), (![1, -38, -22, 1], 0),
          (![-2, -30, -26, 2], 0), (![0, -32, -26, 2], 0), (![1, -35, -25, 1], 0),
          (![11, -34, -23, 1], 0), (![6, -38, -22, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 255. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -22, -22, 11], 0), (![-18, 9, -18, 9], 0), (![-2, -27, -26, 1], 0),
          (![0, -16, -24, 2], 0), (![6, 12, -12, 6], 0), (![-2, -37, -26, 1], 0),
          (![7, -37, -25, 1], 0), (![-2, -38, -26, 1], 0), (![0, -40, -25, 1], 0),
          (![3, -38, -26, 1], 0), (![-2, -23, -26, 1], 0), (![-4, -30, -28, 2], 0),
          (![4, -32, -28, 4], 0), (![1, -38, -27, 1], 0), (![5, -37, -27, 1], 0),
          (![-1, -41, -26, 1], 0), (![0, -36, -28, 1], 0), (![0, -31, -28, 1], 0),
          (![4, -35, -28, 1], 0), (![0, -24, -24, 12], 0), (![2, -42, -26, 2], 0),
          (![3, -41, -27, 1], 0), (![-3, -36, -30, 3], 0), (![2, -40, -28, 1], 0),
          (![1, -41, -28, 1], 0), (![6, -39, -28, 1], 0), (![4, -19, -26, 1], 0),
          (![-2, -36, -30, 2], 0), (![20, -24, -24, 2], 0), (![2, -25, -28, 1], 0),
          (![4, -25, -28, 1], 0), (![0, -24, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 255. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -37, -30, 1], 0), (![-1, -38, -30, 1], 0), (![5, -24, -28, 1], 0),
          (![-4, -20, -28, 2], 0), (![14, -40, -26, 2], 0), (![-3, -24, -30, 3], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 255. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Witnesses :
    Fin 5 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block004Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative255_checked :
    ∀ b : Fin 5,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Block004_checked

/-- The checked finite certificate for representative 255. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative255 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative255_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative255Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative255_checked

/-- Escalation code for representative 256. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 3, 24)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative256_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 256. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 256. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative256_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Block000_checked

/-- The checked finite certificate for representative 256. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative256 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative256_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative256Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative256_checked

/-- Escalation code for representative 257. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 14)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative257_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 257. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![-1, 1, -1, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 257. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative257_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Block000_checked

/-- The checked finite certificate for representative 257. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative257 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative257_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative257Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative257_checked

/-- Escalation code for representative 258. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 15)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative258_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 258. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, 0, -1, 1], 0), (![0, -1, -1, 1], 0), (![-1, -2, -3, 1], 0),
          (![-4, 0, -2, 2], 0), (![0, -2, -2, 2], 0), (![0, 1, -3, 1], 0),
          (![0, -3, -5, 1], 0), (![-6, 0, -3, 3], 0), (![4, -4, -5, 1], 0),
          (![2, -9, -5, 1], 0), (![0, -3, -3, 3], 0), (![-2, -4, -6, 2], 0),
          (![-8, 0, -4, 4], 0), (![-1, -11, -8, 1], 0), (![2, -3, -7, 1], 0),
          (![2, -12, -8, 1], 0), (![0, -14, -8, 1], 0), (![1, -14, -8, 1], 0),
          (![5, 6, -3, 1], 0), (![0, -4, -4, 4], 0), (![0, 2, -6, 2], 0),
          (![1, -15, -10, 1], 0), (![-2, -15, -11, 1], 0), (![-2, -10, -11, 1], 0),
          (![3, -15, -11, 1], 0), (![-3, -6, -9, 3], 0), (![7, -16, -8, 1], 0),
          (![0, -6, -10, 2], 0), (![-12, 0, -6, 6], 0), (![3, -17, -12, 1], 0),
          (![1, -14, -13, 1], 0), (![2, -16, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 258. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -11, -13, 1], 0), (![4, -17, -13, 1], 0), (![7, -18, -12, 1], 0),
          (![8, -8, -10, 2], 0), (![4, -18, -10, 2], 0), (![3, -19, -14, 1], 0),
          (![-1, -23, -12, 1], 0), (![-14, 0, -7, 7], 0), (![1, -15, -15, 1], 0),
          (![-1, -14, -15, 1], 0), (![0, -13, -15, 1], 0), (![0, -6, -6, 6], 0),
          (![-4, -8, -12, 4], 0), (![1, -21, -16, 1], 0), (![0, 3, -9, 3], 0),
          (![5, -23, -15, 1], 0), (![0, -10, -15, 1], 0), (![-2, -21, -17, 1], 0),
          (![-2, -17, -17, 1], 0), (![-16, 0, -8, 8], 0), (![-2, -22, -16, 2], 0),
          (![4, -23, -17, 1], 0), (![-1, -22, -18, 1], 0), (![6, -4, -13, 1], 0),
          (![7, -23, -17, 1], 0), (![8, -21, -17, 1], 0), (![0, -7, -7, 7], 0),
          (![4, -6, -14, 2], 0), (![4, -24, -16, 2], 0), (![0, -9, -15, 3], 0),
          (![-2, -19, -19, 1], 0), (![9, -15, -17, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 258. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, 0, -9, 9], 0), (![7, -28, -17, 1], 0), (![-1, -24, -20, 1], 0),
          (![0, -28, -16, 2], 0), (![2, -28, -16, 2], 0), (![-1, -31, -18, 1], 0),
          (![-1, -29, -20, 1], 0), (![-2, -32, -17, 1], 0), (![0, -30, -20, 1], 0),
          (![-2, -25, -21, 1], 0), (![3, -14, -19, 1], 0), (![10, 12, -6, 2], 0),
          (![0, -8, -8, 8], 0), (![5, -26, -21, 1], 0), (![0, -31, -21, 1], 0),
          (![12, -12, -15, 3], 0), (![0, -32, -21, 1], 0), (![1, -32, -21, 1], 0),
          (![6, -27, -15, 3], 0), (![0, 4, -12, 4], 0), (![2, -30, -20, 2], 0),
          (![3, -31, -22, 1], 0), (![-1, -33, -22, 1], 0), (![-1, -27, -23, 1], 0),
          (![-1, -31, -23, 1], 0), (![6, -17, -21, 1], 0), (![5, -16, -21, 1], 0),
          (![-4, -30, -22, 2], 0), (![-4, -20, -22, 2], 0), (![5, -24, -23, 1], 0),
          (![13, -30, -21, 1], 0), (![4, -22, -23, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 258. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, 0, -11, 11], 0), (![0, -9, -9, 9], 0), (![7, -22, -23, 1], 0),
          (![6, -30, -22, 2], 0), (![-6, -12, -18, 6], 0), (![-1, -38, -22, 1], 0),
          (![1, -30, -25, 1], 0), (![0, -28, -25, 1], 0), (![10, -34, -23, 1], 0),
          (![4, -29, -25, 1], 0), (![0, -25, -25, 1], 0), (![14, -32, -16, 2], 0),
          (![0, -12, -20, 4], 0), (![-1, -16, -23, 1], 0), (![1, -32, -26, 1], 0),
          (![1, -23, -25, 1], 0), (![11, -19, -23, 1], 0), (![16, -29, -23, 1], 0),
          (![7, -24, -25, 1], 0), (![-24, 0, -12, 12], 0), (![6, -34, -24, 2], 0),
          (![5, -36, -26, 1], 0), (![-3, -33, -24, 3], 0), (![-1, -35, -27, 1], 0),
          (![2, -30, -27, 1], 0), (![-2, -37, -27, 1], 0), (![-1, -38, -27, 1], 0),
          (![2, -28, -26, 2], 0), (![4, -32, -26, 2], 0), (![1, -41, -26, 1], 0),
          (![-1, -40, -27, 1], 0), (![0, -34, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 258. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -36, -28, 1], 0), (![-2, -41, -27, 1], 0), (![5, -34, -28, 1], 0),
          (![-2, -22, -26, 2], 0), (![8, -34, -26, 2], 0), (![6, -9, -21, 3], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 258. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Witnesses :
    Fin 5 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block004Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative258_checked :
    ∀ b : Fin 5,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Block004_checked

/-- The checked finite certificate for representative 258. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative258 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative258_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative258Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative258_checked

/-- Escalation code for representative 259. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 16)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative259_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 259. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -1, -1, 1], 0), (![-2, -2, -1, 1], 0), (![0, -2, -3, 1], 0),
          (![-4, -2, -2, 2], 0), (![-4, -4, -2, 2], 0), (![-1, -7, -4, 1], 0),
          (![0, -8, -5, 1], 0), (![-6, -3, -3, 3], 0), (![2, -8, -6, 1], 0),
          (![-1, -10, -6, 1], 0), (![-6, -6, -3, 3], 0), (![0, -4, -6, 2], 0),
          (![-8, -4, -4, 4], 0), (![1, -11, -8, 1], 0), (![-1, -11, -9, 1], 0),
          (![-1, -12, -9, 1], 0), (![4, -13, -6, 1], 0), (![0, -14, -9, 1], 0),
          (![-1, -14, -10, 1], 0), (![-8, -8, -4, 4], 0), (![-2, -14, -8, 2], 0),
          (![-2, -12, -11, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 259. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative259_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Block000_checked

/-- The checked finite certificate for representative 259. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative259 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative259_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative259Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative259_checked

/-- Escalation code for representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 17)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -1, -1, 1], 0), (![-1, -2, -1, 1], 0), (![2, 5, 1, 1], 0),
          (![-2, -2, -2, 2], 0), (![-2, -4, -2, 2], 0), (![-1, -4, -5, 1], 0),
          (![-1, -7, -6, 1], 0), (![-3, -3, -3, 3], 0), (![-2, -8, -7, 1], 0),
          (![0, -7, -7, 1], 0), (![-3, -6, -3, 3], 0), (![4, 10, 2, 2], 0),
          (![-4, -4, -4, 4], 0), (![3, -9, -8, 1], 0), (![-1, -8, -9, 1], 0),
          (![-1, -13, -9, 1], 0), (![-2, -6, -9, 1], 0), (![3, -14, -8, 1], 0),
          (![2, -15, -9, 1], 0), (![-4, -8, -4, 4], 0), (![-2, -8, -10, 2], 0),
          (![1, -14, -11, 1], 0), (![0, -9, -11, 1], 0), (![-1, -17, -11, 1], 0),
          (![0, -16, -12, 1], 0), (![6, 15, 3, 3], 0), (![0, -19, -11, 1], 0),
          (![-2, -14, -12, 2], 0), (![-6, -6, -6, 6], 0), (![5, -17, -12, 1], 0),
          (![11, -13, -10, 1], 0), (![-1, -21, -11, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -4, -11, 1], 0), (![1, -4, -11, 1], 0), (![1, -22, -12, 1], 0),
          (![-4, -16, -14, 2], 0), (![0, -14, -14, 2], 0), (![1, -18, -15, 1], 0),
          (![-1, -14, -15, 1], 0), (![-7, -7, -7, 7], 0), (![1, -13, -15, 1], 0),
          (![0, -23, -15, 1], 0), (![-1, -22, -16, 1], 0), (![-6, -12, -6, 6], 0),
          (![8, 20, 4, 4], 0), (![5, -19, -16, 1], 0), (![-3, -12, -15, 3], 0),
          (![-2, -18, -17, 1], 0), (![1, -17, -17, 1], 0), (![3, -18, -17, 1], 0),
          (![-2, -15, -17, 1], 0), (![-8, -8, -8, 8], 0), (![6, -18, -16, 2], 0),
          (![5, -16, -17, 1], 0), (![3, -24, -18, 1], 0), (![8, -18, -17, 1], 0),
          (![3, -13, -17, 1], 0), (![5, -28, -15, 1], 0), (![-7, -14, -7, 7], 0),
          (![-2, -16, -18, 2], 0), (![-2, -26, -18, 2], 0), (![-3, -21, -18, 3], 0),
          (![-2, -17, -19, 1], 0), (![2, -28, -19, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-9, -9, -9, 9], 0), (![7, -20, -19, 1], 0), (![1, -28, -20, 1], 0),
          (![-4, -12, -18, 2], 0), (![6, -28, -16, 2], 0), (![1, -32, -17, 1], 0),
          (![1, -24, -21, 1], 0), (![2, -26, -21, 1], 0), (![-1, -21, -21, 1], 0),
          (![4, -27, -21, 1], 0), (![0, -7, -17, 1], 0), (![4, -30, -18, 2], 0),
          (![-8, -16, -8, 8], 0), (![1, -27, -22, 1], 0), (![3, -28, -22, 1], 0),
          (![-6, -24, -21, 3], 0), (![-1, -17, -21, 1], 0), (![6, -19, -21, 1], 0),
          (![0, -21, -21, 3], 0), (![-4, -16, -20, 4], 0), (![2, -28, -22, 2], 0),
          (![3, -33, -22, 1], 0), (![9, -32, -21, 1], 0), (![6, -34, -21, 1], 0),
          (![21, -21, -17, 1], 0), (![9, -34, -20, 1], 0), (![-1, -30, -24, 1], 0),
          (![0, -18, -22, 2], 0), (![-2, -34, -22, 2], 0), (![-1, -33, -24, 1], 0),
          (![1, -37, -22, 1], 0), (![6, -14, -21, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-11, -11, -11, 11], 0), (![-9, -18, -9, 9], 0), (![1, -30, -25, 1], 0),
          (![0, -32, -24, 2], 0), (![12, 30, 6, 6], 0), (![4, -29, -25, 1], 0),
          (![0, -25, -25, 1], 0), (![1, -25, -25, 1], 0), (![7, -29, -25, 1], 0),
          (![4, -11, -21, 1], 0), (![0, -23, -25, 1], 0), (![0, -38, -22, 2], 0),
          (![-4, -28, -24, 4], 0), (![-1, -36, -26, 1], 0), (![-1, -37, -26, 1], 0),
          (![2, -40, -24, 1], 0), (![6, -38, -25, 1], 0), (![4, -39, -25, 1], 0),
          (![-2, -35, -27, 1], 0), (![-12, -12, -12, 12], 0), (![10, -34, -24, 2], 0),
          (![0, -37, -27, 1], 0), (![9, -27, -24, 3], 0), (![6, -32, -27, 1], 0),
          (![5, -37, -27, 1], 0), (![4, -19, -25, 1], 0), (![8, -35, -27, 1], 0),
          (![22, -26, -20, 2], 0), (![-2, -42, -22, 2], 0), (![0, -41, -27, 1], 0),
          (![7, -41, -26, 1], 0), (![10, -36, -27, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -41, -27, 1], 0), (![-2, -23, -27, 1], 0), (![-2, -43, -27, 1], 0),
          (![0, -8, -22, 2], 0), (![2, -8, -22, 2], 0), (![-3, -24, -27, 3], 0),
          (![-1, -40, -29, 1], 0), (![-13, -13, -13, 13], 0), (![-3, -39, -27, 3], 0),
          (![14, 35, 7, 7], 0), (![7, -38, -29, 1], 0), (![2, -44, -24, 2], 0),
          (![-8, -32, -28, 4], 0), (![-1, -39, -30, 1], 0), (![1, -40, -30, 1], 0),
          (![4, -14, -25, 1], 0), (![-2, -26, -29, 1], 0), (![-11, -22, -11, 11], 0),
          (![3, -26, -29, 1], 0), (![0, -28, -28, 4], 0), (![2, -36, -30, 2], 0),
          (![-1, -44, -30, 1], 0), (![2, -37, -31, 1], 0), (![-6, -18, -27, 3], 0),
          (![4, -36, -31, 1], 0), (![-2, -47, -29, 1], 0), (![9, -42, -24, 3], 0),
          (![-2, -28, -30, 2], 0), (![-14, -14, -14, 14], 0), (![-1, -48, -29, 1], 0),
          (![7, -42, -31, 1], 0), (![-2, -40, -32, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -42, -32, 1], 0), (![1, -42, -32, 1], 0), (![13, -26, -29, 1], 0),
          (![2, -26, -30, 2], 0), (![0, -46, -30, 2], 0), (![11, -34, -31, 1], 0),
          (![3, -45, -32, 1], 0), (![0, -46, -32, 1], 0), (![4, -50, -29, 1], 0),
          (![6, -45, -27, 3], 0), (![5, -46, -32, 1], 0), (![-2, -44, -32, 2], 0),
          (![-12, -24, -12, 12], 0), (![3, -44, -33, 1], 0), (![6, -49, -31, 1], 0),
          (![-2, -34, -33, 1], 0), (![17, -25, -29, 1], 0), (![3, -34, -33, 1], 0),
          (![2, -51, -31, 1], 0), (![16, 40, 8, 8], 0), (![10, -38, -32, 2], 0),
          (![-1, -45, -34, 1], 0), (![1, -51, -32, 1], 0), (![3, -49, -33, 1], 0),
          (![4, -52, -31, 1], 0), (![19, -36, -31, 1], 0), (![1, -52, -32, 1], 0),
          (![-6, -24, -30, 6], 0), (![-4, -36, -34, 2], 0), (![9, -43, -34, 1], 0),
          (![3, -42, -33, 3], 0), (![0, -40, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -44, -35, 1], 0), (![2, -39, -35, 1], 0), (![1, -48, -35, 1], 0),
          (![2, -34, -34, 2], 0), (![6, -36, -34, 2], 0), (![2, -49, -35, 1], 0),
          (![1, -50, -35, 1], 0), (![6, -48, -35, 1], 0), (![0, -44, -36, 1], 0),
          (![-1, -46, -36, 1], 0), (![-13, -26, -13, 13], 0), (![-4, -30, -34, 2], 0),
          (![-16, -16, -16, 16], 0), (![0, -27, -33, 3], 0), (![0, -53, -35, 1], 0),
          (![1, -53, -35, 1], 0), (![-3, -51, -33, 3], 0), (![5, -56, -32, 1], 0),
          (![-1, -52, -36, 1], 0), (![12, -36, -32, 4], 0), (![10, -32, -34, 2], 0),
          (![3, -24, -33, 1], 0), (![0, -41, -37, 1], 0), (![-2, -50, -37, 1], 0),
          (![6, -46, -37, 1], 0), (![0, -51, -37, 1], 0), (![6, -55, -35, 1], 0),
          (![6, -48, -36, 2], 0), (![16, -36, -34, 2], 0), (![-2, -53, -37, 1], 0),
          (![0, -37, -37, 1], 0), (![0, -48, -36, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -42, -37, 1], 0), (![11, -46, -37, 1], 0), (![18, 45, 9, 9], 0),
          (![6, -26, -34, 2], 0), (![10, -56, -30, 2], 0), (![5, -36, -37, 1], 0),
          (![1, -56, -37, 1], 0), (![-17, -17, -17, 17], 0), (![20, -48, -35, 1], 0),
          (![13, -50, -37, 1], 0), (![-2, -47, -39, 1], 0), (![-14, -28, -14, 14], 0),
          (![-4, -32, -36, 4], 0), (![2, -45, -39, 1], 0), (![4, -45, -39, 1], 0),
          (![-1, -53, -39, 1], 0), (![1, -25, -35, 1], 0), (![0, -57, -33, 3], 0),
          (![8, -47, -39, 1], 0), (![-4, -52, -36, 4], 0), (![-6, -42, -36, 6], 0),
          (![9, -50, -39, 1], 0), (![-1, -49, -40, 1], 0), (![0, -50, -40, 1], 0),
          (![9, -53, -39, 1], 0), (![6, -31, -37, 1], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Witnesses :
    Fin 8 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block007Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative260_checked :
    ∀ b : Fin 8,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Block007_checked

/-- The checked finite certificate for representative 260. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative260 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative260_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative260Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative260_checked

/-- Escalation code for representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 18)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, 1, -1, 1], 0), (![-1, -2, -2, 1], 0), (![-1, -5, -3, 1], 0),
          (![-4, 2, -2, 2], 0), (![-2, -4, -4, 2], 0), (![1, -5, -5, 1], 0),
          (![-1, -9, -5, 1], 0), (![-6, 3, -3, 3], 0), (![-1, -6, -7, 1], 0),
          (![1, -9, -7, 1], 0), (![-3, -6, -6, 3], 0), (![-2, -10, -6, 2], 0),
          (![-8, 4, -4, 4], 0), (![-2, -10, -9, 1], 0), (![0, -14, -7, 1], 0),
          (![0, -7, -9, 1], 0), (![0, -13, -10, 1], 0), (![-1, -14, -10, 1], 0),
          (![1, -15, -10, 1], 0), (![-4, -8, -8, 4], 0), (![2, -10, -10, 2], 0),
          (![1, -17, -9, 1], 0), (![-2, -18, -9, 1], 0), (![0, -14, -12, 1], 0),
          (![2, -16, -12, 1], 0), (![-3, -15, -9, 3], 0), (![-2, -16, -13, 1], 0),
          (![-2, -18, -10, 2], 0), (![-12, 6, -6, 6], 0), (![2, -18, -13, 1], 0),
          (![4, -18, -13, 1], 0), (![-2, -18, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -20, -14, 1], 0), (![3, -18, -14, 1], 0), (![1, -21, -14, 1], 0),
          (![-2, -12, -14, 2], 0), (![2, -18, -14, 2], 0), (![1, -15, -15, 1], 0),
          (![2, -14, -15, 1], 0), (![-14, 7, -7, 7], 0), (![6, -22, -14, 1], 0),
          (![6, -20, -15, 1], 0), (![2, -24, -15, 1], 0), (![-6, -12, -12, 6], 0),
          (![-4, -20, -12, 4], 0), (![-1, -21, -17, 1], 0), (![3, -15, -15, 3], 0),
          (![9, -14, -15, 1], 0), (![2, -9, -15, 1], 0), (![2, -16, -17, 1], 0),
          (![-1, -23, -18, 1], 0), (![-16, 8, -8, 8], 0), (![-4, -20, -18, 2], 0),
          (![4, -26, -17, 1], 0), (![9, -21, -17, 1], 0), (![-2, -27, -18, 1], 0),
          (![-2, -25, -19, 1], 0), (![-2, -20, -19, 1], 0), (![-7, -14, -14, 7], 0),
          (![0, -28, -14, 2], 0), (![0, -14, -18, 2], 0), (![-3, -27, -15, 3], 0),
          (![1, -25, -20, 1], 0), (![2, -24, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, 9, -9, 9], 0), (![1, -28, -20, 1], 0), (![3, -31, -18, 1], 0),
          (![0, -26, -20, 2], 0), (![-2, -28, -20, 2], 0), (![10, -26, -19, 1], 0),
          (![5, -31, -19, 1], 0), (![-2, -13, -19, 1], 0), (![6, -30, -20, 1], 0),
          (![3, -13, -19, 1], 0), (![-1, -27, -22, 1], 0), (![2, -30, -20, 2], 0),
          (![-8, -16, -16, 8], 0), (![16, -14, -17, 1], 0), (![5, -33, -20, 1], 0),
          (![-3, -18, -21, 3], 0), (![2, -32, -22, 1], 0), (![7, -27, -22, 1], 0),
          (![3, -27, -21, 3], 0), (![4, -20, -20, 4], 0), (![2, -34, -18, 2], 0),
          (![-1, -23, -23, 1], 0), (![-2, -22, -23, 1], 0), (![2, -33, -23, 1], 0),
          (![-2, -30, -24, 1], 0), (![7, -25, -23, 1], 0), (![1, -32, -24, 1], 0),
          (![-4, -36, -18, 2], 0), (![0, -28, -24, 2], 0), (![3, -33, -24, 1], 0),
          (![8, -22, -23, 1], 0), (![6, -32, -24, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, 11, -11, 11], 0), (![-9, -18, -18, 9], 0), (![7, -37, -22, 1], 0),
          (![4, -32, -24, 2], 0), (![-6, -30, -18, 6], 0), (![1, -25, -25, 1], 0),
          (![7, -29, -25, 1], 0), (![7, -18, -23, 1], 0), (![-2, -34, -26, 1], 0),
          (![1, -23, -25, 1], 0), (![3, -34, -26, 1], 0), (![-4, -32, -26, 2], 0),
          (![-4, -36, -20, 4], 0), (![13, -33, -24, 1], 0), (![6, -38, -25, 1], 0),
          (![4, -39, -25, 1], 0), (![1, -34, -27, 1], 0), (![2, -32, -27, 1], 0),
          (![-1, -37, -27, 1], 0), (![-24, 12, -12, 12], 0), (![4, -36, -26, 2], 0),
          (![-1, -27, -27, 1], 0), (![-6, -30, -27, 3], 0), (![-1, -26, -27, 1], 0),
          (![-2, -36, -28, 1], 0), (![7, -37, -27, 1], 0), (![-1, -38, -28, 1], 0),
          (![8, -36, -26, 2], 0), (![-4, -36, -28, 2], 0), (![6, -18, -25, 1], 0),
          (![7, -35, -28, 1], 0), (![2, -40, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -35, -29, 1], 0), (![0, -36, -29, 1], 0), (![0, -32, -29, 1], 0),
          (![-4, -40, -28, 2], 0), (![6, -36, -28, 2], 0), (![0, -42, -21, 3], 0),
          (![1, -41, -29, 1], 0), (![-26, 13, -13, 13], 0), (![0, -21, -27, 3], 0),
          (![-7, -35, -21, 7], 0), (![-1, -39, -30, 1], 0), (![2, -42, -28, 2], 0),
          (![-4, -24, -28, 4], 0), (![6, -42, -29, 1], 0), (![0, -26, -29, 1], 0),
          (![6, -38, -30, 1], 0), (![0, -43, -30, 1], 0), (![-11, -22, -22, 11], 0),
          (![-1, -44, -30, 1], 0), (![4, -36, -28, 4], 0), (![2, -30, -30, 2], 0),
          (![-2, -34, -31, 1], 0), (![7, -47, -27, 1], 0), (![0, -39, -30, 3], 0),
          (![-2, -23, -29, 1], 0), (![-2, -44, -31, 1], 0), (![-3, -42, -30, 3], 0),
          (![4, -28, -30, 2], 0), (![-28, 14, -14, 14], 0), (![-1, -41, -32, 1], 0),
          (![10, -46, -29, 1], 0), (![2, -42, -32, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -44, -32, 1], 0), (![1, -44, -32, 1], 0), (![-1, -49, -30, 1], 0),
          (![12, -44, -28, 2], 0), (![12, -40, -30, 2], 0), (![13, -39, -31, 1], 0),
          (![-2, -42, -33, 1], 0), (![-1, -38, -33, 1], 0), (![2, -43, -33, 1], 0),
          (![3, -45, -30, 3], 0), (![-1, -35, -33, 1], 0), (![4, -48, -30, 2], 0),
          (![-12, -24, -24, 12], 0), (![1, -49, -32, 1], 0), (![-1, -33, -33, 1], 0),
          (![8, -49, -31, 1], 0), (![-2, -43, -34, 1], 0), (![1, -42, -34, 1], 0),
          (![3, -43, -34, 1], 0), (![-8, -40, -24, 8], 0), (![-2, -42, -34, 2], 0),
          (![7, -33, -33, 1], 0), (![2, -50, -33, 1], 0), (![-2, -48, -34, 1], 0),
          (![6, -46, -34, 1], 0), (![3, -48, -34, 1], 0), (![3, -51, -33, 1], 0),
          (![6, -30, -30, 6], 0), (![18, -28, -30, 2], 0), (![-1, -39, -35, 1], 0),
          (![3, -51, -27, 3], 0), (![1, -38, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -45, -35, 1], 0), (![-1, -49, -35, 1], 0), (![1, -52, -34, 1], 0),
          (![4, -18, -30, 2], 0), (![4, -32, -34, 2], 0), (![1, -35, -35, 1], 0),
          (![9, -39, -35, 1], 0), (![-1, -34, -35, 1], 0), (![3, -26, -33, 1], 0),
          (![11, -45, -35, 1], 0), (![-13, -26, -26, 13], 0), (![-2, -46, -36, 2], 0),
          (![-32, 16, -16, 16], 0), (![-6, -54, -27, 3], 0), (![10, -50, -35, 1], 0),
          (![-1, -54, -35, 1], 0), (![0, -42, -36, 3], 0), (![-1, -47, -37, 1], 0),
          (![15, -45, -35, 1], 0), (![-8, -40, -36, 4], 0), (![8, -52, -34, 2], 0),
          (![4, -42, -37, 1], 0), (![5, -49, -37, 1], 0), (![0, -39, -37, 1], 0),
          (![4, -51, -37, 1], 0), (![2, -52, -37, 1], 0), (![4, -52, -37, 1], 0),
          (![18, -42, -34, 2], 0), (![-4, -54, -36, 2], 0), (![0, -54, -37, 1], 0),
          (![12, -54, -35, 1], 0), (![6, -48, -36, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -52, -38, 1], 0), (![3, -51, -38, 1], 0), (![-9, -45, -27, 9], 0),
          (![-4, -50, -38, 2], 0), (![-4, -40, -38, 2], 0), (![0, -34, -37, 1], 0),
          (![-1, -57, -37, 1], 0), (![-34, 17, -17, 17], 0), (![-2, -45, -39, 1], 0),
          (![7, -53, -38, 1], 0), (![0, -52, -39, 1], 0), (![-14, -28, -28, 14], 0),
          (![0, -56, -28, 4], 0), (![0, -42, -39, 1], 0), (![9, -59, -35, 1], 0),
          (![0, -41, -39, 1], 0), (![5, -42, -39, 1], 0), (![-6, -48, -39, 3], 0),
          (![0, -56, -39, 1], 0), (![0, -28, -36, 4], 0), (![-6, -54, -30, 6], 0),
          (![11, -47, -39, 1], 0), (![1, -53, -40, 1], 0), (![12, -55, -38, 1], 0),
          (![2, -54, -40, 1], 0), (![5, -57, -39, 1], 0), (![1, -37, -39, 1], 0),
          (![2, -50, -40, 2], 0), (![4, -48, -40, 2], 0), (![5, -55, -40, 1], 0),
          (![7, -35, -35, 7], 0), (![10, -50, -40, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -58, -40, 1], 0), (![1, -58, -40, 1], 0), (![6, -36, -39, 1], 0),
          (![-36, 18, -18, 18], 0), (![2, -56, -40, 2], 0), (![24, -54, -35, 1], 0),
          (![6, -54, -39, 3], 0), (![0, -60, -40, 1], 0), (![1, -62, -39, 1], 0),
          (![10, -36, -39, 1], 0), (![5, -60, -40, 1], 0), (![6, -62, -36, 2], 0),
          (![0, -52, -40, 4], 0), (![9, -59, -40, 1], 0), (![3, -63, -39, 1], 0),
          (![4, -52, -42, 1], 0), (![2, -56, -42, 1], 0), (![-1, -57, -42, 1], 0),
          (![7, -52, -42, 1], 0), (![-4, -56, -40, 4], 0), (![20, -52, -38, 2], 0),
          (![12, -54, -39, 3], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Witnesses :
    Fin 9 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block008Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative261_checked :
    ∀ b : Fin 9,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Block008_checked

/-- The checked finite certificate for representative 261. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative261 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative261_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative261Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative261_checked

/-- Escalation code for representative 262. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 19)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative262_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 262. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, 1, -1, 1], 0), (![1, 0, -1, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 262. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative262_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Block000_checked

/-- The checked finite certificate for representative 262. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative262 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative262_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative262Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative262_checked

/-- Escalation code for representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 20)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -2, -2, 1], 0), (![-1, -3, -2, 1], 0), (![2, -2, -3, 1], 0),
          (![-4, -4, -4, 2], 0), (![-2, -6, -4, 2], 0), (![0, -8, -5, 1], 0),
          (![4, -4, -5, 1], 0), (![-6, -6, -6, 3], 0), (![-2, -11, -7, 1], 0),
          (![2, -10, -7, 1], 0), (![-3, -9, -6, 3], 0), (![4, -4, -6, 2], 0),
          (![-8, -8, -8, 4], 0), (![5, -9, -8, 1], 0), (![7, -5, -7, 1], 0),
          (![0, -13, -10, 1], 0), (![0, -15, -10, 1], 0), (![1, -15, -10, 1], 0),
          (![-2, -10, -11, 1], 0), (![-4, -12, -8, 4], 0), (![0, -16, -10, 2], 0),
          (![-1, -15, -12, 1], 0), (![6, -12, -11, 1], 0), (![0, -7, -11, 1], 0),
          (![-1, -16, -13, 1], 0), (![6, -6, -9, 3], 0), (![-1, -20, -12, 1], 0),
          (![8, -8, -10, 2], 0), (![-12, -12, -12, 6], 0), (![4, -12, -13, 1], 0),
          (![5, -19, -13, 1], 0), (![0, -9, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -21, -13, 1], 0), (![-1, -19, -15, 1], 0), (![1, -15, -15, 1], 0),
          (![-4, -22, -14, 2], 0), (![4, -20, -14, 2], 0), (![1, -13, -15, 1], 0),
          (![1, -21, -16, 1], 0), (![-14, -14, -14, 7], 0), (![5, -24, -13, 1], 0),
          (![5, -23, -15, 1], 0), (![-2, -22, -17, 1], 0), (![-6, -18, -12, 6], 0),
          (![8, -8, -12, 4], 0), (![-2, -16, -17, 1], 0), (![0, -24, -15, 3], 0),
          (![2, -25, -17, 1], 0), (![0, -24, -18, 1], 0), (![1, -24, -18, 1], 0),
          (![-1, -26, -18, 1], 0), (![-16, -16, -16, 8], 0), (![10, -18, -16, 2], 0),
          (![-2, -24, -19, 1], 0), (![4, -28, -17, 1], 0), (![-2, -19, -19, 1], 0),
          (![0, -29, -18, 1], 0), (![3, -19, -19, 1], 0), (![-7, -21, -14, 7], 0),
          (![14, -10, -14, 2], 0), (![0, -26, -20, 2], 0), (![12, -12, -15, 3], 0),
          (![-1, -29, -20, 1], 0), (![8, -19, -19, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, -18, -18, 9], 0), (![0, -26, -21, 1], 0), (![0, -22, -21, 1], 0),
          (![0, -30, -20, 2], 0), (![2, -30, -20, 2], 0), (![-2, -20, -21, 1], 0),
          (![1, -31, -21, 1], 0), (![-2, -27, -22, 1], 0), (![2, -28, -22, 1], 0),
          (![-1, -30, -22, 1], 0), (![-1, -34, -20, 1], 0), (![-4, -20, -22, 2], 0),
          (![-8, -24, -16, 8], 0), (![6, -32, -21, 1], 0), (![1, -29, -23, 1], 0),
          (![-6, -33, -21, 3], 0), (![-1, -32, -23, 1], 0), (![4, -26, -23, 1], 0),
          (![6, -30, -21, 3], 0), (![0, -32, -20, 4], 0), (![-2, -30, -24, 2], 0),
          (![-1, -21, -23, 1], 0), (![3, -29, -24, 1], 0), (![7, -32, -23, 1], 0),
          (![-2, -34, -24, 1], 0), (![6, -34, -23, 1], 0), (![3, -34, -24, 1], 0),
          (![12, -24, -22, 2], 0), (![0, -14, -22, 2], 0), (![0, -28, -25, 1], 0),
          (![9, -21, -23, 1], 0), (![4, -29, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, -22, -22, 11], 0), (![-9, -27, -18, 9], 0), (![7, -29, -25, 1], 0),
          (![-2, -32, -26, 2], 0), (![12, -12, -18, 6], 0), (![1, -23, -25, 1], 0),
          (![3, -39, -24, 1], 0), (![0, -36, -26, 1], 0), (![0, -37, -26, 1], 0),
          (![1, -37, -26, 1], 0), (![5, -36, -26, 1], 0), (![-2, -40, -24, 2], 0),
          (![16, -16, -20, 4], 0), (![-2, -36, -27, 1], 0), (![7, -39, -25, 1], 0),
          (![-1, -28, -27, 1], 0), (![-2, -27, -27, 1], 0), (![2, -38, -27, 1], 0),
          (![-2, -26, -27, 1], 0), (![-24, -24, -24, 12], 0), (![8, -24, -26, 2], 0),
          (![-1, -37, -28, 1], 0), (![15, -27, -24, 3], 0), (![4, -36, -28, 1], 0),
          (![6, -34, -28, 1], 0), (![-2, -42, -27, 1], 0), (![7, -36, -28, 1], 0),
          (![10, -38, -26, 2], 0), (![0, -18, -26, 2], 0), (![4, -44, -25, 1], 0),
          (![9, -37, -28, 1], 0), (![2, -42, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -42, -28, 1], 0), (![11, -34, -28, 1], 0), (![7, -43, -27, 1], 0),
          (![8, -42, -26, 2], 0), (![-2, -38, -30, 2], 0), (![21, -15, -21, 3], 0),
          (![2, -20, -27, 1], 0), (![-26, -26, -26, 13], 0), (![0, -39, -30, 3], 0),
          (![14, -14, -21, 7], 0), (![5, -40, -30, 1], 0), (![2, -30, -30, 2], 0),
          (![-8, -44, -28, 4], 0), (![9, -45, -27, 1], 0), (![-2, -40, -31, 1], 0),
          (![-2, -35, -31, 1], 0), (![3, -40, -31, 1], 0), (![-11, -33, -22, 11], 0),
          (![11, -38, -30, 1], 0), (![8, -40, -28, 4], 0), (![2, -26, -30, 2], 0),
          (![7, -47, -28, 1], 0), (![8, -40, -31, 1], 0), (![0, -45, -30, 3], 0),
          (![-2, -42, -32, 1], 0), (![0, -46, -31, 1], 0), (![3, -45, -30, 3], 0),
          (![2, -42, -32, 2], 0), (![-28, -28, -28, 14], 0), (![-1, -45, -32, 1], 0),
          (![-2, -48, -31, 1], 0), (![-2, -46, -32, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -42, -32, 1], 0), (![-1, -41, -33, 1], 0), (![-1, -37, -33, 1], 0),
          (![10, -48, -26, 2], 0), (![10, -46, -30, 2], 0), (![2, -36, -33, 1], 0),
          (![4, -36, -33, 1], 0), (![5, -44, -33, 1], 0), (![2, -52, -28, 1], 0),
          (![-6, -30, -33, 3], 0), (![9, -41, -33, 1], 0), (![-4, -44, -34, 2], 0),
          (![-12, -36, -24, 12], 0), (![2, -32, -33, 1], 0), (![-1, -31, -33, 1], 0),
          (![1, -52, -31, 1], 0), (![11, -44, -33, 1], 0), (![5, -49, -33, 1], 0),
          (![10, -34, -33, 1], 0), (![16, -16, -24, 8], 0), (![-4, -32, -34, 2], 0),
          (![7, -31, -33, 1], 0), (![0, -40, -35, 1], 0), (![1, -40, -35, 1], 0),
          (![2, -39, -35, 1], 0), (![0, -38, -35, 1], 0), (![11, -49, -33, 1], 0),
          (![0, -48, -30, 6], 0), (![4, -50, -34, 2], 0), (![-1, -27, -33, 1], 0),
          (![-3, -45, -36, 3], 0), (![0, -35, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -46, -36, 1], 0), (![1, -46, -36, 1], 0), (![2, -34, -35, 1], 0),
          (![0, -48, -36, 2], 0), (![2, -48, -36, 2], 0), (![5, -47, -36, 1], 0),
          (![1, -53, -35, 1], 0), (![11, -48, -35, 1], 0), (![-1, -56, -33, 1], 0),
          (![10, -50, -35, 1], 0), (![-13, -39, -26, 13], 0), (![-2, -52, -36, 2], 0),
          (![-32, -32, -32, 16], 0), (![18, -36, -33, 3], 0), (![4, -48, -37, 1], 0),
          (![-1, -40, -37, 1], 0), (![0, -21, -33, 3], 0), (![4, -50, -37, 1], 0),
          (![8, -46, -37, 1], 0), (![20, -36, -32, 4], 0), (![-4, -48, -38, 2], 0),
          (![9, -43, -37, 1], 0), (![10, -24, -33, 1], 0), (![0, -49, -38, 1], 0),
          (![4, -47, -38, 1], 0), (![-1, -51, -38, 1], 0), (![-1, -52, -38, 1], 0),
          (![8, -56, -34, 2], 0), (![-4, -38, -38, 2], 0), (![-2, -56, -37, 1], 0),
          (![12, -40, -37, 1], 0), (![-3, -48, -39, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -57, -37, 1], 0), (![7, -52, -38, 1], 0), (![18, -18, -27, 9], 0),
          (![0, -58, -36, 2], 0), (![6, -38, -38, 2], 0), (![8, -56, -37, 1], 0),
          (![-2, -32, -37, 1], 0), (![-34, -34, -34, 17], 0), (![2, -57, -38, 1], 0),
          (![7, -33, -37, 1], 0), (![7, -56, -38, 1], 0), (![-14, -42, -28, 14], 0),
          (![28, -20, -28, 4], 0), (![-1, -49, -40, 1], 0), (![2, -60, -37, 1], 0),
          (![0, -59, -38, 1], 0), (![16, -49, -38, 1], 0), (![-3, -60, -36, 3], 0),
          (![5, -59, -38, 1], 0), (![0, -52, -40, 4], 0), (![24, -24, -30, 6], 0),
          (![11, -25, -35, 1], 0), (![5, -55, -40, 1], 0), (![12, -57, -38, 1], 0),
          (![10, -50, -40, 1], 0), (![-2, -50, -41, 1], 0), (![1, -58, -40, 1], 0),
          (![-2, -58, -40, 2], 0), (![16, -38, -38, 2], 0), (![5, -51, -41, 1], 0),
          (![0, -56, -35, 7], 0), (![1, -56, -41, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -57, -41, 1], 0), (![1, -57, -41, 1], 0), (![-2, -58, -41, 1], 0),
          (![-36, -36, -36, 18], 0), (![0, -52, -42, 2], 0), (![10, -52, -41, 1], 0),
          (![12, -36, -39, 3], 0), (![2, -53, -42, 1], 0), (![-2, -56, -42, 1], 0),
          (![6, -42, -41, 1], 0), (![3, -56, -42, 1], 0), (![0, -44, -42, 2], 0),
          (![0, -60, -40, 4], 0), (![1, -63, -40, 1], 0), (![13, -55, -41, 1], 0),
          (![4, -58, -42, 1], 0), (![8, -56, -42, 1], 0), (![-1, -60, -42, 1], 0),
          (![-1, -51, -43, 1], 0), (![4, -60, -40, 4], 0), (![-4, -40, -42, 2], 0),
          (![15, -57, -39, 3], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Witnesses :
    Fin 9 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block008Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative263_checked :
    ∀ b : Fin 9,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Block008_checked

/-- The checked finite certificate for representative 263. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative263 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative263_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative263Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative263_checked

/-- Escalation code for representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 21)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -2, -1, 1], 0), (![-2, -3, -3, 1], 0), (![-1, -6, -4, 1], 0),
          (![-4, -4, -2, 2], 0), (![-4, -6, -6, 2], 0), (![-1, -8, -6, 1], 0),
          (![-2, -9, -7, 1], 0), (![-6, -6, -3, 3], 0), (![-2, -10, -8, 1], 0),
          (![6, -3, -5, 1], 0), (![-6, -9, -9, 3], 0), (![-2, -12, -8, 2], 0),
          (![-8, -8, -4, 4], 0), (![3, -13, -8, 1], 0), (![-1, -14, -10, 1], 0),
          (![2, -6, -9, 1], 0), (![-2, -12, -11, 1], 0), (![-2, -11, -11, 1], 0),
          (![2, -15, -11, 1], 0), (![-8, -12, -12, 4], 0), (![-2, -16, -12, 2], 0),
          (![-1, -18, -11, 1], 0), (![-1, -19, -10, 1], 0), (![4, -8, -11, 1], 0),
          (![-2, -18, -13, 1], 0), (![-3, -18, -12, 3], 0), (![0, -11, -13, 1], 0),
          (![-4, -18, -14, 2], 0), (![-12, -12, -6, 6], 0), (![1, -19, -14, 1], 0),
          (![-1, -21, -14, 1], 0), (![0, -22, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -20, -15, 1], 0), (![0, -15, -15, 1], 0), (![4, -19, -15, 1], 0),
          (![-4, -20, -16, 2], 0), (![12, -6, -10, 2], 0), (![1, -24, -14, 1], 0),
          (![-1, -23, -16, 1], 0), (![-14, -14, -7, 7], 0), (![1, -25, -15, 1], 0),
          (![-2, -19, -17, 1], 0), (![7, -20, -16, 1], 0), (![-12, -18, -18, 6], 0),
          (![-4, -24, -16, 4], 0), (![3, -24, -17, 1], 0), (![-3, -24, -18, 3], 0),
          (![-2, -14, -17, 1], 0), (![0, -28, -15, 1], 0), (![3, -14, -17, 1], 0),
          (![5, -8, -15, 1], 0), (![-16, -16, -8, 8], 0), (![6, -26, -16, 2], 0),
          (![-1, -26, -19, 1], 0), (![4, -21, -19, 1], 0), (![3, -29, -17, 1], 0),
          (![-1, -17, -19, 1], 0), (![-1, -24, -20, 1], 0), (![-14, -21, -21, 7], 0),
          (![-2, -28, -20, 2], 0), (![4, -12, -18, 2], 0), (![-6, -27, -21, 3], 0),
          (![6, -29, -19, 1], 0), (![-2, -26, -21, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, -18, -9, 9], 0), (![2, -23, -21, 1], 0), (![-1, -30, -21, 1], 0),
          (![-4, -24, -22, 2], 0), (![-4, -22, -22, 2], 0), (![10, -29, -19, 1], 0),
          (![7, -28, -21, 1], 0), (![8, -26, -21, 1], 0), (![-1, -33, -21, 1], 0),
          (![7, -30, -21, 1], 0), (![2, -11, -19, 1], 0), (![4, -30, -22, 2], 0),
          (![-16, -24, -24, 8], 0), (![-2, -25, -23, 1], 0), (![3, -30, -23, 1], 0),
          (![-6, -30, -24, 3], 0), (![2, -36, -19, 1], 0), (![6, -27, -23, 1], 0),
          (![18, -9, -15, 3], 0), (![-4, -32, -24, 4], 0), (![-2, -36, -22, 2], 0),
          (![5, -22, -23, 1], 0), (![5, -29, -24, 1], 0), (![0, -34, -24, 1], 0),
          (![0, -38, -20, 1], 0), (![10, -31, -23, 1], 0), (![1, -30, -25, 1], 0),
          (![-2, -38, -20, 2], 0), (![8, -16, -22, 2], 0), (![4, -29, -25, 1], 0),
          (![0, -25, -25, 1], 0), (![1, -25, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, -22, -11, 11], 0), (![-18, -27, -27, 9], 0), (![0, -23, -25, 1], 0),
          (![-4, -36, -26, 2], 0), (![-6, -36, -24, 6], 0), (![10, -37, -23, 1], 0),
          (![3, -36, -26, 1], 0), (![6, -16, -23, 1], 0), (![6, -38, -25, 1], 0),
          (![4, -39, -25, 1], 0), (![7, -10, -21, 1], 0), (![0, -22, -26, 2], 0),
          (![-8, -36, -28, 4], 0), (![-1, -40, -26, 1], 0), (![7, -38, -26, 1], 0),
          (![10, -38, -25, 1], 0), (![14, -34, -25, 1], 0), (![4, -19, -25, 1], 0),
          (![1, -36, -28, 1], 0), (![-24, -24, -12, 12], 0), (![2, -38, -28, 2], 0),
          (![3, -42, -26, 1], 0), (![9, -39, -24, 3], 0), (![-2, -40, -28, 1], 0),
          (![6, -12, -23, 1], 0), (![3, -40, -28, 1], 0), (![1, -34, -29, 1], 0),
          (![-2, -42, -28, 2], 0), (![0, -44, -26, 2], 0), (![4, -37, -29, 1], 0),
          (![-1, -45, -26, 1], 0), (![-1, -41, -29, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -29, -29, 1], 0), (![-1, -42, -29, 1], 0), (![14, -19, -25, 1], 0),
          (![0, -40, -30, 2], 0), (![0, -30, -30, 2], 0), (![-3, -42, -30, 3], 0),
          (![5, -38, -30, 1], 0), (![-26, -26, -13, 13], 0), (![6, -18, -27, 3], 0),
          (![-7, -42, -28, 7], 0), (![9, -42, -29, 1], 0), (![8, -38, -30, 2], 0),
          (![-8, -40, -32, 4], 0), (![-2, -41, -31, 1], 0), (![1, -45, -30, 1], 0),
          (![-1, -33, -31, 1], 0), (![-2, -32, -31, 1], 0), (![-22, -33, -33, 11], 0),
          (![-2, -31, -31, 1], 0), (![24, -12, -20, 4], 0), (![2, -48, -28, 2], 0),
          (![-1, -30, -31, 1], 0), (![3, -39, -32, 1], 0), (![-6, -36, -33, 3], 0),
          (![-2, -44, -32, 1], 0), (![-2, -47, -31, 1], 0), (![-6, -33, -33, 3], 0),
          (![-2, -46, -32, 2], 0), (![-28, -28, -14, 14], 0), (![4, -21, -29, 1], 0),
          (![0, -41, -33, 1], 0), (![-2, -38, -33, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -37, -33, 1], 0), (![3, -38, -33, 1], 0), (![-2, -35, -33, 1], 0),
          (![2, -50, -30, 2], 0), (![-4, -38, -34, 2], 0), (![5, -36, -33, 1], 0),
          (![-2, -33, -33, 1], 0), (![8, -38, -33, 1], 0), (![3, -33, -33, 1], 0),
          (![6, -45, -33, 3], 0), (![6, -47, -33, 1], 0), (![14, -40, -32, 2], 0),
          (![-24, -36, -36, 12], 0), (![-1, -47, -34, 1], 0), (![7, -42, -34, 1], 0),
          (![-2, -30, -33, 1], 0), (![-1, -53, -31, 1], 0), (![0, -51, -33, 1], 0),
          (![-1, -44, -35, 1], 0), (![-8, -48, -32, 8], 0), (![6, -48, -34, 2], 0),
          (![5, -49, -34, 1], 0), (![1, -38, -35, 1], 0), (![0, -48, -35, 1], 0),
          (![-1, -49, -35, 1], 0), (![7, -44, -35, 1], 0), (![5, -48, -35, 1], 0),
          (![-6, -48, -36, 6], 0), (![-4, -28, -34, 2], 0), (![-1, -45, -36, 1], 0),
          (![-3, -54, -33, 3], 0), (![7, -49, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -48, -36, 1], 0), (![6, -35, -35, 1], 0), (![-1, -50, -36, 1], 0),
          (![0, -56, -30, 2], 0), (![6, -28, -34, 2], 0), (![7, -34, -35, 1], 0),
          (![3, -51, -36, 1], 0), (![-2, -52, -36, 1], 0), (![21, -41, -33, 1], 0),
          (![3, -52, -36, 1], 0), (![-26, -39, -39, 13], 0), (![10, -16, -30, 2], 0),
          (![-32, -32, -16, 16], 0), (![-3, -57, -30, 3], 0), (![10, -53, -35, 1], 0),
          (![8, -52, -36, 1], 0), (![12, -24, -33, 3], 0), (![23, -38, -33, 1], 0),
          (![3, -58, -33, 1], 0), (![12, -52, -32, 4], 0), (![-2, -52, -38, 2], 0),
          (![3, -48, -38, 1], 0), (![1, -51, -38, 1], 0), (![14, -50, -36, 1], 0),
          (![15, -33, -35, 1], 0), (![13, -52, -36, 1], 0), (![-1, -60, -31, 1], 0),
          (![8, -42, -38, 2], 0), (![6, -58, -34, 2], 0), (![16, -53, -35, 1], 0),
          (![-1, -46, -39, 1], 0), (![-6, -54, -39, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -44, -39, 1], 0), (![-1, -52, -39, 1], 0), (![-9, -54, -36, 9], 0),
          (![-2, -34, -38, 2], 0), (![-2, -48, -40, 2], 0), (![1, -54, -39, 1], 0),
          (![2, -41, -39, 1], 0), (![-34, -34, -17, 17], 0), (![4, -60, -36, 1], 0),
          (![-1, -56, -39, 1], 0), (![1, -50, -40, 1], 0), (![-28, -42, -42, 14], 0),
          (![-4, -56, -40, 4], 0), (![1, -53, -40, 1], 0), (![4, -57, -39, 1], 0),
          (![2, -54, -40, 1], 0), (![4, -54, -40, 1], 0), (![0, -33, -39, 3], 0),
          (![0, -59, -39, 1], 0), (![8, -24, -36, 4], 0), (![-12, -54, -42, 6], 0),
          (![12, -41, -39, 1], 0), (![-1, -48, -41, 1], 0), (![-1, -53, -41, 1], 0),
          (![-2, -46, -41, 1], 0), (![17, -58, -36, 1], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Witnesses :
    Fin 8 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block007Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative264_checked :
    ∀ b : Fin 8,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Block007_checked

/-- The checked finite certificate for representative 264. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative264 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative264_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative264Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative264_checked

/-- Escalation code for representative 265. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 4, 22)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative265_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 265. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -3, -2, 1], 0), (![-2, -4, -3, 1], 0), (![3, -3, -2, 1], 0),
          (![-4, -6, -4, 2], 0), (![-4, -8, -6, 2], 0), (![-1, -9, -5, 1], 0),
          (![-2, -10, -7, 1], 0), (![-6, -9, -6, 3], 0), (![3, -10, -7, 1], 0),
          (![0, -12, -7, 1], 0), (![-6, -12, -9, 3], 0), (![6, -6, -4, 2], 0),
          (![-8, -12, -8, 4], 0), (![-2, -6, -9, 1], 0), (![-1, -5, -9, 1], 0),
          (![0, -15, -10, 1], 0), (![1, -14, -11, 1], 0), (![2, -12, -11, 1], 0),
          (![-1, -17, -11, 1], 0), (![-8, -16, -12, 4], 0), (![-2, -18, -10, 2], 0),
          (![1, -17, -12, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 265. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative265_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Block000_checked

/-- The checked finite certificate for representative 265. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative265 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative265_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative265Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative265_checked

/-- Escalation code for representative 266. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 5, 14)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative266_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 266. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 266. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative266_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Block000_checked

/-- The checked finite certificate for representative 266. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative266 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative266_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative266Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative266_checked

/-- Escalation code for representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 5, 15)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -1, -1, 1], 0), (![-1, -2, -1, 1], 0), (![2, -1, -2, 1], 0),
          (![-4, -2, -2, 2], 0), (![-2, -4, -2, 2], 0), (![0, -7, -4, 1], 0),
          (![4, -3, -4, 1], 0), (![-6, -3, -3, 3], 0), (![-2, -10, -6, 1], 0),
          (![2, -9, -6, 1], 0), (![-3, -6, -3, 3], 0), (![4, -2, -4, 2], 0),
          (![-8, -4, -4, 4], 0), (![5, -8, -7, 1], 0), (![7, -4, -6, 1], 0),
          (![0, -12, -9, 1], 0), (![0, -14, -9, 1], 0), (![1, -14, -9, 1], 0),
          (![-2, -9, -10, 1], 0), (![-4, -8, -4, 4], 0), (![0, -14, -8, 2], 0),
          (![-1, -14, -11, 1], 0), (![6, -11, -10, 1], 0), (![0, -6, -10, 1], 0),
          (![-1, -15, -12, 1], 0), (![6, -3, -6, 3], 0), (![-1, -19, -11, 1], 0),
          (![8, -6, -8, 2], 0), (![-12, -6, -6, 6], 0), (![4, -11, -12, 1], 0),
          (![5, -18, -12, 1], 0), (![0, -8, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -20, -12, 1], 0), (![-1, -18, -14, 1], 0), (![1, -14, -14, 1], 0),
          (![-4, -20, -12, 2], 0), (![4, -18, -12, 2], 0), (![1, -12, -14, 1], 0),
          (![1, -20, -15, 1], 0), (![-14, -7, -7, 7], 0), (![5, -23, -12, 1], 0),
          (![5, -22, -14, 1], 0), (![-2, -21, -16, 1], 0), (![-6, -12, -6, 6], 0),
          (![8, -4, -8, 4], 0), (![-2, -15, -16, 1], 0), (![0, -21, -12, 3], 0),
          (![2, -24, -16, 1], 0), (![0, -23, -17, 1], 0), (![1, -23, -17, 1], 0),
          (![-1, -25, -17, 1], 0), (![-16, -8, -8, 8], 0), (![10, -16, -14, 2], 0),
          (![-2, -23, -18, 1], 0), (![4, -27, -16, 1], 0), (![-2, -18, -18, 1], 0),
          (![0, -28, -17, 1], 0), (![3, -18, -18, 1], 0), (![-7, -14, -7, 7], 0),
          (![14, -8, -12, 2], 0), (![0, -24, -18, 2], 0), (![12, -9, -12, 3], 0),
          (![-1, -28, -19, 1], 0), (![8, -18, -18, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, -9, -9, 9], 0), (![0, -25, -20, 1], 0), (![0, -21, -20, 1], 0),
          (![0, -28, -18, 2], 0), (![2, -28, -18, 2], 0), (![-2, -19, -20, 1], 0),
          (![1, -30, -20, 1], 0), (![-2, -26, -21, 1], 0), (![2, -27, -21, 1], 0),
          (![-1, -29, -21, 1], 0), (![-1, -33, -19, 1], 0), (![-4, -18, -20, 2], 0),
          (![-8, -16, -8, 8], 0), (![6, -31, -20, 1], 0), (![1, -28, -22, 1], 0),
          (![-6, -30, -18, 3], 0), (![-1, -31, -22, 1], 0), (![4, -25, -22, 1], 0),
          (![6, -27, -18, 3], 0), (![0, -28, -16, 4], 0), (![-2, -28, -22, 2], 0),
          (![-1, -20, -22, 1], 0), (![3, -28, -23, 1], 0), (![7, -31, -22, 1], 0),
          (![-2, -33, -23, 1], 0), (![6, -33, -22, 1], 0), (![3, -33, -23, 1], 0),
          (![12, -22, -20, 2], 0), (![0, -12, -20, 2], 0), (![0, -27, -24, 1], 0),
          (![9, -20, -22, 1], 0), (![4, -28, -24, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, -11, -11, 11], 0), (![-9, -18, -9, 9], 0), (![7, -28, -24, 1], 0),
          (![-2, -30, -24, 2], 0), (![12, -6, -12, 6], 0), (![1, -22, -24, 1], 0),
          (![3, -38, -23, 1], 0), (![0, -35, -25, 1], 0), (![0, -36, -25, 1], 0),
          (![1, -36, -25, 1], 0), (![5, -35, -25, 1], 0), (![-2, -38, -22, 2], 0),
          (![16, -12, -16, 4], 0), (![-2, -35, -26, 1], 0), (![7, -38, -24, 1], 0),
          (![-1, -27, -26, 1], 0), (![-2, -26, -26, 1], 0), (![2, -37, -26, 1], 0),
          (![-2, -25, -26, 1], 0), (![-24, -12, -12, 12], 0), (![8, -22, -24, 2], 0),
          (![-1, -36, -27, 1], 0), (![15, -24, -21, 3], 0), (![4, -35, -27, 1], 0),
          (![6, -33, -27, 1], 0), (![-2, -41, -26, 1], 0), (![7, -35, -27, 1], 0),
          (![10, -36, -24, 2], 0), (![0, -16, -24, 2], 0), (![4, -43, -24, 1], 0),
          (![9, -36, -27, 1], 0), (![2, -41, -27, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -41, -27, 1], 0), (![11, -33, -27, 1], 0), (![7, -42, -26, 1], 0),
          (![8, -40, -24, 2], 0), (![-2, -36, -28, 2], 0), (![21, -12, -18, 3], 0),
          (![2, -19, -26, 1], 0), (![-26, -13, -13, 13], 0), (![0, -36, -27, 3], 0),
          (![14, -7, -14, 7], 0), (![5, -39, -29, 1], 0), (![2, -28, -28, 2], 0),
          (![-8, -40, -24, 4], 0), (![9, -44, -26, 1], 0), (![-2, -39, -30, 1], 0),
          (![-2, -34, -30, 1], 0), (![3, -39, -30, 1], 0), (![-11, -22, -11, 11], 0),
          (![11, -37, -29, 1], 0), (![8, -36, -24, 4], 0), (![2, -24, -28, 2], 0),
          (![7, -46, -27, 1], 0), (![8, -39, -30, 1], 0), (![0, -42, -27, 3], 0),
          (![-2, -41, -31, 1], 0), (![0, -45, -30, 1], 0), (![3, -42, -27, 3], 0),
          (![2, -40, -30, 2], 0), (![-28, -14, -14, 14], 0), (![-1, -44, -31, 1], 0),
          (![-2, -47, -30, 1], 0), (![-2, -45, -31, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -41, -31, 1], 0), (![-1, -40, -32, 1], 0), (![-1, -36, -32, 1], 0),
          (![10, -46, -24, 2], 0), (![10, -44, -28, 2], 0), (![2, -35, -32, 1], 0),
          (![4, -35, -32, 1], 0), (![5, -43, -32, 1], 0), (![2, -51, -27, 1], 0),
          (![-6, -27, -30, 3], 0), (![9, -40, -32, 1], 0), (![-4, -42, -32, 2], 0),
          (![-12, -24, -12, 12], 0), (![2, -31, -32, 1], 0), (![-1, -30, -32, 1], 0),
          (![1, -51, -30, 1], 0), (![11, -43, -32, 1], 0), (![5, -48, -32, 1], 0),
          (![10, -33, -32, 1], 0), (![16, -8, -16, 8], 0), (![-4, -30, -32, 2], 0),
          (![7, -30, -32, 1], 0), (![0, -39, -34, 1], 0), (![1, -39, -34, 1], 0),
          (![2, -38, -34, 1], 0), (![0, -37, -34, 1], 0), (![11, -48, -32, 1], 0),
          (![0, -42, -24, 6], 0), (![4, -48, -32, 2], 0), (![-1, -26, -32, 1], 0),
          (![-3, -42, -33, 3], 0), (![0, -34, -34, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -45, -35, 1], 0), (![1, -45, -35, 1], 0), (![2, -33, -34, 1], 0),
          (![0, -46, -34, 2], 0), (![2, -46, -34, 2], 0), (![5, -46, -35, 1], 0),
          (![1, -52, -34, 1], 0), (![11, -47, -34, 1], 0), (![-1, -55, -32, 1], 0),
          (![10, -49, -34, 1], 0), (![-13, -26, -13, 13], 0), (![-2, -50, -34, 2], 0),
          (![-32, -16, -16, 16], 0), (![18, -33, -30, 3], 0), (![4, -47, -36, 1], 0),
          (![-1, -39, -36, 1], 0), (![0, -18, -30, 3], 0), (![4, -49, -36, 1], 0),
          (![8, -45, -36, 1], 0), (![20, -32, -28, 4], 0), (![-4, -46, -36, 2], 0),
          (![9, -42, -36, 1], 0), (![10, -23, -32, 1], 0), (![0, -48, -37, 1], 0),
          (![4, -46, -37, 1], 0), (![-1, -50, -37, 1], 0), (![-1, -51, -37, 1], 0),
          (![8, -54, -32, 2], 0), (![-4, -36, -36, 2], 0), (![-2, -55, -36, 1], 0),
          (![12, -39, -36, 1], 0), (![-3, -45, -36, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -56, -36, 1], 0), (![7, -51, -37, 1], 0), (![18, -9, -18, 9], 0),
          (![0, -56, -34, 2], 0), (![6, -36, -36, 2], 0), (![8, -55, -36, 1], 0),
          (![-2, -31, -36, 1], 0), (![-34, -17, -17, 17], 0), (![2, -56, -37, 1], 0),
          (![7, -32, -36, 1], 0), (![7, -55, -37, 1], 0), (![-14, -28, -14, 14], 0),
          (![28, -16, -24, 4], 0), (![-1, -48, -39, 1], 0), (![2, -59, -36, 1], 0),
          (![0, -58, -37, 1], 0), (![16, -48, -37, 1], 0), (![-3, -57, -33, 3], 0),
          (![5, -58, -37, 1], 0), (![0, -48, -36, 4], 0), (![24, -18, -24, 6], 0),
          (![11, -24, -34, 1], 0), (![5, -54, -39, 1], 0), (![12, -56, -37, 1], 0),
          (![10, -49, -39, 1], 0), (![-2, -49, -40, 1], 0), (![1, -57, -39, 1], 0),
          (![-2, -56, -38, 2], 0), (![16, -36, -36, 2], 0), (![5, -50, -40, 1], 0),
          (![0, -49, -28, 7], 0), (![1, -55, -40, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -56, -40, 1], 0), (![1, -56, -40, 1], 0), (![-2, -57, -40, 1], 0),
          (![-36, -18, -18, 18], 0), (![0, -50, -40, 2], 0), (![10, -51, -40, 1], 0),
          (![12, -33, -36, 3], 0), (![2, -52, -41, 1], 0), (![-2, -55, -41, 1], 0),
          (![6, -41, -40, 1], 0), (![3, -55, -41, 1], 0), (![0, -42, -40, 2], 0),
          (![0, -56, -36, 4], 0), (![1, -62, -39, 1], 0), (![13, -54, -40, 1], 0),
          (![4, -57, -41, 1], 0), (![8, -55, -41, 1], 0), (![-1, -59, -41, 1], 0),
          (![-1, -50, -42, 1], 0), (![4, -56, -36, 4], 0), (![-4, -38, -40, 2], 0),
          (![15, -54, -36, 3], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Witnesses :
    Fin 9 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block008Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative267_checked :
    ∀ b : Fin 9,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Block008_checked

/-- The checked finite certificate for representative 267. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative267 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative267_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative267Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative267_checked

/-- Escalation code for representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 5, 16)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -1, -1, 1], 0), (![-2, 3, 0, 1], 0), (![-2, -5, -3, 1], 0),
          (![-2, -2, -2, 2], 0), (![-4, 6, 0, 2], 0), (![-2, -7, -5, 1], 0),
          (![-1, -6, -6, 1], 0), (![-3, -3, -3, 3], 0), (![-1, -8, -7, 1], 0),
          (![0, -9, -7, 1], 0), (![-6, 9, 0, 3], 0), (![-4, -10, -6, 2], 0),
          (![-4, -4, -4, 4], 0), (![2, -7, -8, 1], 0), (![-2, -13, -9, 1], 0),
          (![4, -12, -8, 1], 0), (![-2, -12, -10, 1], 0), (![0, -11, -10, 1], 0),
          (![0, -15, -10, 1], 0), (![-8, 12, 0, 4], 0), (![-4, -14, -10, 2], 0),
          (![-2, -17, -10, 1], 0), (![2, -16, -11, 1], 0), (![3, -17, -10, 1], 0),
          (![0, -12, -12, 1], 0), (![-6, -15, -9, 3], 0), (![4, -13, -12, 1], 0),
          (![-2, -12, -12, 2], 0), (![-6, -6, -6, 6], 0), (![2, -17, -13, 1], 0),
          (![-2, -20, -13, 1], 0), (![2, -8, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -20, -13, 1], 0), (![6, -9, -12, 1], 0), (![13, -12, -10, 1], 0),
          (![-2, -16, -14, 2], 0), (![0, -18, -14, 2], 0), (![0, -20, -15, 1], 0),
          (![-2, -22, -15, 1], 0), (![-7, -7, -7, 7], 0), (![3, -22, -15, 1], 0),
          (![-1, -20, -16, 1], 0), (![-1, -16, -16, 1], 0), (![-12, 18, 0, 6], 0),
          (![-8, -20, -12, 4], 0), (![2, -15, -16, 1], 0), (![-6, -21, -15, 3], 0),
          (![-1, -23, -17, 1], 0), (![1, -24, -17, 1], 0), (![4, -25, -16, 1], 0),
          (![9, -20, -16, 1], 0), (![-8, -8, -8, 8], 0), (![4, -14, -16, 2], 0),
          (![-2, -25, -18, 1], 0), (![-1, -10, -16, 1], 0), (![-1, -17, -18, 1], 0),
          (![-2, -16, -18, 1], 0), (![-2, -23, -19, 1], 0), (![-14, 21, 0, 7], 0),
          (![-4, -26, -18, 2], 0), (![8, -24, -16, 2], 0), (![-3, -18, -18, 3], 0),
          (![4, -29, -18, 1], 0), (![-2, -24, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-9, -9, -9, 9], 0), (![0, -21, -20, 1], 0), (![-2, -29, -20, 1], 0),
          (![-4, -24, -20, 2], 0), (![0, -22, -20, 2], 0), (![1, -30, -20, 1], 0),
          (![0, -28, -21, 1], 0), (![1, -28, -21, 1], 0), (![-1, -30, -21, 1], 0),
          (![-2, -33, -19, 1], 0), (![1, -16, -20, 1], 0), (![0, -30, -20, 2], 0),
          (![-16, 24, 0, 8], 0), (![0, -29, -22, 1], 0), (![0, -33, -21, 1], 0),
          (![-3, -24, -21, 3], 0), (![0, -32, -22, 1], 0), (![1, -32, -22, 1], 0),
          (![0, -27, -21, 3], 0), (![-8, -28, -20, 4], 0), (![-4, -34, -20, 2], 0),
          (![1, -34, -22, 1], 0), (![2, -32, -23, 1], 0), (![-1, -36, -21, 1], 0),
          (![-1, -34, -23, 1], 0), (![-2, -37, -20, 1], 0), (![-2, -35, -23, 1], 0),
          (![4, -32, -22, 2], 0), (![6, -34, -20, 2], 0), (![-2, -36, -23, 1], 0),
          (![7, -18, -22, 1], 0), (![3, -36, -23, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-11, -11, -11, 11], 0), (![-18, 27, 0, 9], 0), (![4, -37, -23, 1], 0),
          (![0, -24, -24, 2], 0), (![-12, -30, -18, 6], 0), (![0, -35, -25, 1], 0),
          (![0, -36, -25, 1], 0), (![1, -36, -25, 1], 0), (![5, -35, -25, 1], 0),
          (![4, -39, -23, 1], 0), (![2, -31, -26, 1], 0), (![8, -26, -24, 2], 0),
          (![-4, -24, -24, 4], 0), (![-2, -39, -25, 1], 0), (![-1, -26, -26, 1], 0),
          (![4, -36, -26, 1], 0), (![-1, -25, -26, 1], 0), (![6, -41, -20, 1], 0),
          (![2, -33, -27, 1], 0), (![-12, -12, -12, 12], 0), (![4, -34, -26, 2], 0),
          (![7, -26, -26, 1], 0), (![6, -21, -24, 3], 0), (![-1, -41, -26, 1], 0),
          (![3, -42, -25, 1], 0), (![6, -37, -27, 1], 0), (![-1, -32, -28, 1], 0),
          (![-4, -40, -26, 2], 0), (![4, -16, -24, 2], 0), (![10, -34, -27, 1], 0),
          (![2, -39, -28, 1], 0), (![-2, -40, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -20, -26, 1], 0), (![-2, -41, -28, 1], 0), (![2, -43, -27, 1], 0),
          (![6, -40, -26, 2], 0), (![12, -18, -24, 2], 0), (![-6, -39, -27, 3], 0),
          (![3, -26, -28, 1], 0), (![-13, -13, -13, 13], 0), (![12, -36, -24, 3], 0),
          (![-14, -35, -21, 7], 0), (![-1, -24, -28, 1], 0), (![26, -24, -20, 2], 0),
          (![-4, -32, -28, 4], 0), (![9, -42, -28, 1], 0), (![0, -41, -30, 1], 0),
          (![-2, -32, -30, 1], 0), (![6, -36, -30, 1], 0), (![-22, 33, 0, 11], 0),
          (![9, -44, -28, 1], 0), (![0, -36, -28, 4], 0), (![0, -40, -30, 2], 0),
          (![0, -38, -31, 1], 0), (![2, -40, -31, 1], 0), (![-6, -36, -30, 3], 0),
          (![5, -38, -31, 1], 0), (![0, -43, -31, 1], 0), (![0, -33, -30, 3], 0),
          (![-4, -44, -30, 2], 0), (![-14, -14, -14, 14], 0), (![5, -46, -30, 1], 0),
          (![-1, -38, -32, 1], 0), (![1, -39, -32, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -43, -32, 1], 0), (![13, -32, -30, 1], 0), (![1, -44, -32, 1], 0),
          (![6, -44, -30, 2], 0), (![-2, -40, -32, 2], 0), (![7, -38, -32, 1], 0),
          (![5, -34, -32, 1], 0), (![0, -32, -32, 1], 0), (![-1, -42, -33, 1], 0),
          (![0, -45, -30, 3], 0), (![-1, -48, -32, 1], 0), (![-2, -32, -32, 2], 0),
          (![-24, 36, 0, 12], 0), (![-2, -46, -33, 1], 0), (![4, -50, -31, 1], 0),
          (![-1, -47, -33, 1], 0), (![7, -44, -33, 1], 0), (![7, -48, -32, 1], 0),
          (![-2, -43, -34, 1], 0), (![-16, -40, -24, 8], 0), (![4, -30, -32, 2], 0),
          (![2, -49, -33, 1], 0), (![3, -38, -34, 1], 0), (![1, -27, -32, 1], 0),
          (![-2, -48, -34, 1], 0), (![1, -52, -32, 1], 0), (![3, -48, -34, 1], 0),
          (![-12, -42, -30, 6], 0), (![-2, -46, -34, 2], 0), (![-2, -44, -35, 1], 0),
          (![-6, -51, -30, 3], 0), (![1, -46, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -33, -34, 1], 0), (![0, -55, -30, 1], 0), (![-2, -49, -35, 1], 0),
          (![2, -48, -34, 2], 0), (![8, -50, -32, 2], 0), (![0, -50, -35, 1], 0),
          (![-2, -53, -34, 1], 0), (![9, -52, -33, 1], 0), (![1, -43, -36, 1], 0),
          (![2, -45, -36, 1], 0), (![-26, 39, 0, 13], 0), (![18, -40, -32, 2], 0),
          (![-16, -16, -16, 16], 0), (![6, -48, -33, 3], 0), (![1, -38, -36, 1], 0),
          (![-1, -51, -36, 1], 0), (![9, -51, -30, 3], 0), (![7, -40, -36, 1], 0),
          (![-1, -36, -36, 1], 0), (![8, -28, -32, 4], 0), (![-4, -50, -36, 2], 0),
          (![0, -49, -37, 1], 0), (![4, -48, -37, 1], 0), (![5, -47, -37, 1], 0),
          (![5, -49, -37, 1], 0), (![6, -53, -36, 1], 0), (![15, -24, -32, 1], 0),
          (![-2, -20, -32, 2], 0), (![-2, -34, -36, 2], 0), (![2, -53, -37, 1], 0),
          (![-2, -45, -38, 1], 0), (![0, -36, -36, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -44, -38, 1], 0), (![-2, -51, -38, 1], 0), (![-18, -45, -27, 9], 0),
          (![-4, -32, -36, 2], 0), (![-4, -46, -38, 2], 0), (![10, -52, -37, 1], 0),
          (![-1, -54, -38, 1], 0), (![-17, -17, -17, 17], 0), (![9, -49, -38, 1], 0),
          (![-2, -55, -38, 1], 0), (![4, -39, -38, 1], 0), (![-28, 42, 0, 14], 0),
          (![-8, -52, -36, 4], 0), (![7, -54, -38, 1], 0), (![2, -37, -38, 1], 0),
          (![-1, -57, -38, 1], 0), (![-2, -36, -38, 1], 0), (![12, -39, -36, 3], 0),
          (![3, -36, -38, 1], 0), (![16, -48, -32, 4], 0), (![-6, -36, -36, 6], 0),
          (![6, -59, -37, 1], 0), (![-2, -47, -40, 1], 0), (![-2, -52, -40, 1], 0),
          (![3, -47, -40, 1], 0), (![0, -45, -40, 1], 0), (![17, -56, -36, 1], 0),
          (![8, -58, -36, 2], 0), (![-4, -48, -40, 2], 0), (![12, -37, -38, 1], 0),
          (![-14, -49, -35, 7], 0), (![5, -55, -40, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -61, -38, 1], 0), (![0, -41, -40, 1], 0), (![13, -36, -38, 1], 0),
          (![-18, -18, -18, 18], 0), (![0, -42, -40, 2], 0), (![4, -51, -41, 1], 0),
          (![6, -51, -39, 3], 0), (![-1, -56, -41, 1], 0), (![7, -51, -41, 1], 0),
          (![1, -60, -40, 1], 0), (![11, -56, -40, 1], 0), (![-4, -58, -40, 2], 0),
          (![-8, -48, -40, 4], 0), (![8, -59, -40, 1], 0), (![10, -53, -41, 1], 0),
          (![-1, -53, -42, 1], 0), (![1, -49, -42, 1], 0), (![-1, -48, -42, 1], 0),
          (![0, -47, -42, 1], 0), (![0, -44, -40, 4], 0), (![2, -60, -40, 2], 0),
          (![-6, -60, -39, 3], 0), (![4, -61, -41, 1], 0), (![5, -57, -42, 1], 0),
          (![6, -24, -36, 3], 0), (![1, -44, -42, 1], 0), (![9, -48, -42, 1], 0),
          (![0, -56, -42, 2], 0), (![2, -56, -42, 2], 0), (![-2, -56, -43, 1], 0),
          (![4, -54, -43, 1], 0), (![3, -56, -43, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-19, -19, -19, 19], 0), (![4, -57, -43, 1], 0), (![2, -59, -43, 1], 0),
          (![-2, -60, -42, 2], 0), (![-4, -66, -38, 2], 0), (![8, -56, -43, 1], 0),
          (![15, -54, -42, 1], 0), (![9, -60, -39, 3], 0), (![-1, -62, -43, 1], 0),
          (![-2, -53, -44, 1], 0), (![18, -27, -36, 3], 0), (![2, -32, -40, 2], 0),
          (![0, -60, -40, 4], 0), (![3, -58, -44, 1], 0), (![2, -69, -38, 1], 0),
          (![-2, -48, -44, 1], 0), (![17, -61, -41, 1], 0), (![3, -48, -44, 1], 0),
          (![-2, -65, -43, 1], 0), (![-32, 48, 0, 16], 0), (![0, -58, -44, 2], 0),
          (![-2, -63, -44, 1], 0), (![-2, -57, -45, 1], 0), (![1, -56, -45, 1], 0),
          (![3, -57, -45, 1], 0), (![39, -36, -30, 3], 0), (![8, -65, -43, 1], 0),
          (![0, -66, -42, 2], 0), (![-6, -48, -42, 6], 0), (![-2, -62, -45, 1], 0),
          (![6, -60, -45, 1], 0), (![3, -62, -45, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![16, -64, -42, 1], 0), (![13, -48, -44, 1], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Witnesses :
    Fin 11 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block010Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative268_checked :
    ∀ b : Fin 11,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Block010_checked

/-- The checked finite certificate for representative 268. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative268 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative268_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative268Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative268_checked

/-- Escalation code for representative 269. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 5, 17)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative269_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 269. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![-2, -1, -2, 1], 0), (![1, -4, -3, 1], 0), (![0, 0, 0, 2], 0),
          (![-4, -2, -4, 2], 0), (![1, -6, -5, 1], 0), (![3, -7, -5, 1], 0),
          (![0, 0, 0, 3], 0), (![-2, -10, -7, 1], 0), (![5, -8, -4, 1], 0),
          (![-6, -3, -6, 3], 0), (![2, -8, -6, 2], 0), (![0, 0, 0, 4], 0),
          (![-1, -11, -9, 1], 0), (![1, -13, -9, 1], 0), (![0, -4, -8, 1], 0),
          (![-2, -14, -10, 1], 0), (![-2, -9, -10, 1], 0), (![3, -14, -10, 1], 0),
          (![-8, -4, -8, 4], 0), (![2, -12, -10, 2], 0), (![3, -13, -11, 1], 0),
          (![-2, -15, -12, 1], 0), (![-2, -16, -12, 1], 0), (![2, -12, -12, 1], 0),
          (![3, -12, -9, 3], 0), (![4, -17, -12, 1], 0), (![6, -14, -10, 2], 0),
          (![0, 0, 0, 6], 0), (![1, -19, -13, 1], 0), (![-1, -16, -14, 1], 0),
          (![-1, -15, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 269. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -19, -12, 1], 0), (![0, -13, -14, 1], 0), (![2, -21, -14, 1], 0),
          (![-4, -20, -14, 2], 0), (![10, -16, -8, 2], 0), (![1, -21, -15, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 269. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Witnesses :
    Fin 2 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block001Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative269_checked :
    ∀ b : Fin 2,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Block001_checked

/-- The checked finite certificate for representative 269. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative269 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative269_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative269Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative269_checked

/-- Escalation code for representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 5, 18)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![-2, -3, -2, 1], 0), (![-2, -5, -4, 1], 0), (![0, 0, 0, 2], 0),
          (![-4, -6, -4, 2], 0), (![2, -7, -4, 1], 0), (![0, -9, -6, 1], 0),
          (![0, 0, 0, 3], 0), (![4, -8, -6, 1], 0), (![2, -3, -6, 1], 0),
          (![-6, -9, -6, 3], 0), (![-4, -10, -8, 2], 0), (![0, 0, 0, 4], 0),
          (![4, -11, -8, 1], 0), (![1, -14, -6, 1], 0), (![-2, -12, -10, 1], 0),
          (![1, -3, -8, 1], 0), (![0, -15, -10, 1], 0), (![0, -14, -11, 1], 0),
          (![-8, -12, -8, 4], 0), (![4, -14, -8, 2], 0), (![0, -17, -11, 1], 0),
          (![0, -5, -10, 1], 0), (![1, -5, -10, 1], 0), (![1, -19, -11, 1], 0),
          (![-6, -15, -12, 3], 0), (![0, -18, -13, 1], 0), (![0, -18, -12, 2], 0),
          (![0, 0, 0, 6], 0), (![6, -19, -11, 1], 0), (![-1, -14, -14, 1], 0),
          (![-2, -20, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -21, -10, 1], 0), (![-1, -12, -14, 1], 0), (![0, -20, -15, 1], 0),
          (![8, -16, -12, 2], 0), (![4, -6, -12, 2], 0), (![7, -14, -14, 1], 0),
          (![-1, -18, -16, 1], 0), (![0, 0, 0, 7], 0), (![-1, -23, -16, 1], 0),
          (![2, -25, -13, 1], 0), (![1, -24, -16, 1], 0), (![-12, -18, -12, 6], 0),
          (![-8, -20, -16, 4], 0), (![7, -18, -16, 1], 0), (![6, -21, -12, 3], 0),
          (![0, -12, -16, 1], 0), (![-1, -21, -18, 1], 0), (![-1, -20, -18, 1], 0),
          (![-1, -28, -16, 1], 0), (![0, 0, 0, 8], 0), (![8, -22, -16, 2], 0),
          (![4, -25, -18, 1], 0), (![-2, -25, -19, 1], 0), (![0, -28, -18, 1], 0),
          (![-1, -27, -19, 1], 0), (![4, -24, -19, 1], 0), (![-14, -21, -14, 7], 0),
          (![2, -28, -12, 2], 0), (![-4, -24, -20, 2], 0), (![0, -27, -18, 3], 0),
          (![3, -22, -20, 1], 0), (![0, -20, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 9], 0), (![6, -25, -20, 1], 0), (![0, -27, -21, 1], 0),
          (![2, -6, -16, 2], 0), (![0, -30, -20, 2], 0), (![5, -30, -20, 1], 0),
          (![-1, -10, -18, 1], 0), (![0, -16, -20, 1], 0), (![-2, -28, -22, 1], 0),
          (![0, -32, -21, 1], 0), (![-2, -23, -22, 1], 0), (![0, -28, -22, 2], 0),
          (![-16, -24, -16, 8], 0), (![3, -34, -20, 1], 0), (![-2, -33, -22, 1], 0),
          (![12, -24, -18, 3], 0), (![-1, -31, -23, 1], 0), (![2, -30, -23, 1], 0),
          (![6, -9, -18, 3], 0), (![8, -28, -16, 4], 0), (![0, -34, -22, 2], 0),
          (![10, -15, -20, 1], 0), (![-2, -31, -24, 1], 0), (![-1, -27, -24, 1], 0),
          (![2, -32, -24, 1], 0), (![-2, -25, -24, 1], 0), (![-1, -24, -24, 1], 0),
          (![0, -10, -20, 2], 0), (![2, -10, -20, 2], 0), (![1, -10, -20, 1], 0),
          (![-1, -22, -24, 1], 0), (![-1, -39, -19, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 11], 0), (![-18, -27, -18, 9], 0), (![0, -36, -25, 1], 0),
          (![2, -38, -22, 2], 0), (![-12, -30, -24, 6], 0), (![7, -22, -24, 1], 0),
          (![0, -29, -26, 1], 0), (![1, -29, -26, 1], 0), (![2, -28, -26, 1], 0),
          (![0, -27, -26, 1], 0), (![3, -40, -24, 1], 0), (![0, -36, -26, 2], 0),
          (![0, -36, -24, 4], 0), (![-2, -33, -27, 1], 0), (![6, -37, -26, 1], 0),
          (![3, -33, -27, 1], 0), (![10, -32, -26, 1], 0), (![-2, -38, -27, 1], 0),
          (![2, -23, -26, 1], 0), (![0, 0, 0, 12], 0), (![12, -38, -22, 2], 0),
          (![8, -33, -27, 1], 0), (![12, -33, -24, 3], 0), (![-1, -31, -28, 1], 0),
          (![4, -36, -28, 1], 0), (![8, -38, -27, 1], 0), (![-1, -40, -28, 1], 0),
          (![-2, -28, -28, 2], 0), (![-4, -40, -28, 2], 0), (![-2, -43, -27, 1], 0),
          (![7, -30, -28, 1], 0), (![9, -35, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -28, -28, 1], 0), (![-2, -40, -29, 1], 0), (![-2, -41, -29, 1], 0),
          (![10, -42, -20, 2], 0), (![-2, -24, -28, 2], 0), (![3, -42, -18, 3], 0),
          (![-2, -37, -30, 1], 0), (![0, 0, 0, 13], 0), (![-6, -36, -30, 3], 0),
          (![-14, -35, -28, 7], 0), (![5, -36, -30, 1], 0), (![0, -40, -30, 2], 0),
          (![16, -32, -24, 4], 0), (![3, -42, -30, 1], 0), (![1, -30, -30, 1], 0),
          (![-2, -44, -30, 1], 0), (![1, -39, -31, 1], 0), (![-22, -33, -22, 11], 0),
          (![0, -42, -31, 1], 0), (![8, -12, -24, 4], 0), (![14, -28, -28, 2], 0),
          (![2, -43, -31, 1], 0), (![4, -43, -31, 1], 0), (![3, -9, -24, 3], 0),
          (![13, -37, -30, 1], 0), (![12, -44, -29, 1], 0), (![0, -45, -30, 3], 0),
          (![-2, -36, -32, 2], 0), (![0, 0, 0, 14], 0), (![0, -47, -31, 1], 0),
          (![-2, -49, -30, 1], 0), (![11, -45, -30, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -47, -31, 1], 0), (![2, -48, -31, 1], 0), (![4, -48, -31, 1], 0),
          (![-2, -46, -32, 2], 0), (![4, -50, -26, 2], 0), (![15, -30, -30, 1], 0),
          (![5, -50, -30, 1], 0), (![5, -49, -31, 1], 0), (![8, -24, -30, 1], 0),
          (![0, -42, -33, 3], 0), (![4, -46, -33, 1], 0), (![2, -48, -32, 2], 0),
          (![-24, -36, -24, 12], 0), (![-2, -41, -34, 1], 0), (![-2, -45, -34, 1], 0),
          (![2, -44, -34, 1], 0), (![-1, -37, -34, 1], 0), (![4, -39, -34, 1], 0),
          (![2, -47, -34, 1], 0), (![-16, -40, -32, 8], 0), (![14, -36, -32, 2], 0),
          (![8, -41, -34, 1], 0), (![-1, -34, -34, 1], 0), (![7, -37, -34, 1], 0),
          (![1, -45, -35, 1], 0), (![0, -46, -35, 1], 0), (![-2, -51, -34, 1], 0),
          (![12, -42, -24, 6], 0), (![0, -24, -32, 2], 0), (![-2, -49, -35, 1], 0),
          (![0, -51, -33, 3], 0), (![3, -49, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -52, -34, 1], 0), (![12, -47, -34, 1], 0), (![1, -44, -36, 1], 0),
          (![-2, -42, -36, 2], 0), (![-2, -40, -36, 2], 0), (![4, -43, -36, 1], 0),
          (![0, -39, -36, 1], 0), (![1, -39, -36, 1], 0), (![7, -43, -36, 1], 0),
          (![-2, -55, -34, 1], 0), (![-26, -39, -26, 13], 0), (![-2, -56, -32, 2], 0),
          (![0, 0, 0, 16], 0), (![0, -15, -30, 3], 0), (![7, -38, -36, 1], 0),
          (![1, -55, -35, 1], 0), (![3, -15, -30, 3], 0), (![4, -53, -36, 1], 0),
          (![0, -56, -35, 1], 0), (![16, -44, -32, 4], 0), (![8, -50, -36, 2], 0),
          (![5, -54, -36, 1], 0), (![5, -34, -36, 1], 0), (![10, -52, -36, 1], 0),
          (![-1, -45, -38, 1], 0), (![1, -48, -38, 1], 0), (![0, -43, -38, 1], 0),
          (![-4, -50, -38, 2], 0), (![0, -56, -36, 2], 0), (![16, -47, -36, 1], 0),
          (![0, -53, -38, 1], 0), (![3, -57, -33, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -40, -38, 1], 0), (![6, -57, -36, 1], 0), (![-18, -45, -36, 9], 0),
          (![-2, -54, -38, 2], 0), (![8, -48, -38, 2], 0), (![-2, -51, -39, 1], 0),
          (![4, -49, -39, 1], 0), (![0, 0, 0, 17], 0), (![4, -56, -38, 1], 0),
          (![4, -52, -39, 1], 0), (![2, -54, -39, 1], 0), (![-28, -42, -28, 14], 0),
          (![4, -56, -24, 4], 0), (![8, -51, -39, 1], 0), (![-1, -62, -34, 1], 0),
          (![12, -40, -38, 1], 0), (![-2, -52, -40, 1], 0), (![0, -54, -39, 3], 0),
          (![0, -45, -40, 1], 0), (![-8, -48, -40, 4], 0), (![0, -54, -36, 6], 0),
          (![0, -55, -40, 1], 0), (![0, -33, -38, 1], 0), (![0, -56, -40, 1], 0),
          (![5, -55, -40, 1], 0), (![-2, -57, -40, 1], 0), (![0, -41, -40, 1], 0),
          (![6, -44, -40, 2], 0), (![0, -40, -40, 2], 0), (![11, -50, -40, 1], 0),
          (![14, -49, -28, 7], 0), (![7, -61, -38, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -59, -40, 1], 0), (![6, -52, -41, 1], 0), (![0, -57, -41, 1], 0),
          (![0, 0, 0, 18], 0), (![12, -50, -40, 2], 0), (![13, -54, -40, 1], 0),
          (![18, -57, -33, 3], 0), (![6, -60, -40, 1], 0), (![10, -40, -40, 1], 0),
          (![10, -54, -41, 1], 0), (![6, -61, -40, 1], 0), (![0, -54, -42, 2], 0),
          (![4, -12, -32, 4], 0), (![14, -61, -38, 1], 0), (![16, -55, -40, 1], 0),
          (![10, -24, -36, 1], 0), (![1, -35, -40, 1], 0), (![0, -62, -41, 1], 0),
          (![10, -59, -41, 1], 0), (![0, -60, -40, 4], 0), (![10, -60, -40, 2], 0),
          (![-3, -42, -42, 3], 0), (![2, -55, -43, 1], 0), (![10, -36, -40, 1], 0),
          (![-6, -60, -42, 3], 0), (![0, -58, -43, 1], 0), (![18, -60, -39, 1], 0),
          (![-2, -20, -36, 2], 0), (![0, -32, -40, 2], 0), (![1, -66, -40, 1], 0),
          (![18, -59, -40, 1], 0), (![-1, -61, -43, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 19], 0), (![16, -59, -41, 1], 0), (![-1, -52, -44, 1], 0),
          (![-4, -56, -44, 2], 0), (![0, -64, -42, 2], 0), (![0, -63, -43, 1], 0),
          (![2, -59, -44, 1], 0), (![15, -63, -30, 3], 0), (![5, -63, -43, 1], 0),
          (![-2, -61, -44, 1], 0), (![-3, -36, -42, 3], 0), (![-4, -46, -44, 2], 0),
          (![0, -56, -44, 4], 0), (![4, -47, -44, 1], 0), (![3, -46, -44, 1], 0),
          (![8, -60, -44, 1], 0), (![7, -47, -44, 1], 0), (![-2, -59, -45, 1], 0),
          (![0, -60, -45, 1], 0), (![-32, -48, -32, 16], 0), (![6, -68, -40, 2], 0),
          (![9, -62, -44, 1], 0), (![13, -50, -44, 1], 0), (![14, -52, -44, 1], 0),
          (![19, -55, -43, 1], 0), (![0, -60, -45, 3], 0), (![-2, -64, -45, 1], 0),
          (![-4, -66, -44, 2], 0), (![24, -48, -36, 6], 0), (![-1, -58, -46, 1], 0),
          (![1, -54, -46, 1], 0), (![-1, -53, -46, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -52, -46, 1], 0), (![1, -52, -46, 1], 0), (![6, -59, -46, 1], 0),
          (![-2, -62, -46, 2], 0), (![4, -60, -46, 2], 0), (![5, -62, -46, 1], 0),
          (![0, -49, -46, 1], 0), (![1, -49, -46, 1], 0), (![9, -53, -46, 1], 0),
          (![-1, -48, -46, 1], 0), (![-2, -58, -47, 1], 0), (![12, -18, -36, 6], 0),
          (![16, -56, -32, 8], 0), (![0, -63, -42, 7], 0), (![21, -42, -42, 3], 0),
          (![7, -71, -43, 1], 0), (![3, -63, -47, 1], 0), (![-1, -68, -46, 1], 0),
          (![-22, -55, -44, 11], 0), (![0, -68, -44, 4], 0), (![20, -30, -40, 2], 0),
          (![0, -69, -46, 1], 0), (![8, -63, -47, 1], 0), (![0, -44, -46, 1], 0),
          (![5, -69, -46, 1], 0), (![-1, -60, -48, 1], 0), (![-34, -51, -34, 17], 0),
          (![-4, -62, -48, 2], 0), (![-2, -54, -48, 2], 0), (![-3, -54, -48, 3], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Witnesses :
    Fin 11 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block010Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative270_checked :
    ∀ b : Fin 11,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Block010_checked

/-- The checked finite certificate for representative 270. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative270 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative270_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative270Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative270_checked

/-- Escalation code for representative 271. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 5, 19)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative271_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 271. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -2, -2, 1], 0), (![0, -1, -2, 1], 0), (![0, -5, -4, 1], 0),
          (![-4, -4, -4, 2], 0), (![0, -2, -4, 2], 0), (![-2, -7, -6, 1], 0),
          (![-2, 1, -4, 1], 0), (![-6, -6, -6, 3], 0), (![0, -11, -7, 1], 0),
          (![-2, -9, -8, 1], 0), (![0, -3, -6, 3], 0), (![0, -10, -8, 2], 0),
          (![-8, -8, -8, 4], 0), (![5, -10, -8, 1], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 271. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative271_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Block000_checked

/-- The checked finite certificate for representative 271. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative271 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative271_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative271Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative271_checked

/-- Escalation code for representative 272. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 5, 20)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative272_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 272. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -1, -2, 1], 0), (![-2, -3, -3, 1], 0), (![1, -4, -4, 1], 0),
          (![-2, -2, -4, 2], 0), (![-4, -6, -6, 2], 0), (![-2, -5, -6, 1], 0),
          (![0, -8, -7, 1], 0), (![-3, -3, -6, 3], 0), (![-2, -8, -8, 1], 0),
          (![2, -11, -7, 1], 0), (![-6, -9, -9, 3], 0), (![2, -8, -8, 2], 0),
          (![-4, -4, -8, 4], 0), (![0, -14, -9, 1], 0), (![-2, -9, -10, 1], 0),
          (![5, -12, -9, 1], 0), (![-1, -14, -11, 1], 0), (![-2, -15, -11, 1], 0),
          (![6, -11, -10, 1], 0), (![-8, -12, -12, 4], 0), (![-4, -10, -12, 2], 0),
          (![2, -15, -12, 1], 0), (![-1, -10, -12, 1], 0), (![4, -16, -12, 1], 0),
          (![0, -20, -10, 1], 0), (![3, -12, -12, 3], 0), (![1, -8, -12, 1], 0),
          (![0, -16, -14, 2], 0), (![-6, -6, -12, 6], 0), (![1, -14, -14, 1], 0),
          (![2, -13, -14, 1], 0), (![0, -12, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 272. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -20, -15, 1], 0), (![0, -21, -15, 1], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 272. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Witnesses :
    Fin 2 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block001Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative272_checked :
    ∀ b : Fin 2,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Block001_checked

/-- The checked finite certificate for representative 272. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative272 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative272_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative272Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative272_checked

/-- Escalation code for representative 273. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 6, 14)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative273_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 273. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -1, -1, 1], 0), (![0, 0, -1, 1], 0), (![0, -4, -3, 1], 0),
          (![-4, -2, -2, 2], 0), (![0, 0, -2, 2], 0), (![-2, -6, -5, 1], 0),
          (![-2, 2, -3, 1], 0), (![-6, -3, -3, 3], 0), (![0, -10, -6, 1], 0),
          (![-2, -8, -7, 1], 0), (![0, 0, -3, 3], 0), (![0, -8, -6, 2], 0),
          (![-8, -4, -4, 4], 0), (![5, -9, -7, 1], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 273. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative273_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Block000_checked

/-- The checked finite certificate for representative 273. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative273 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative273_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative273Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative273_checked

/-- Escalation code for representative 274. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 6, 15)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative274_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 274. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, 0, -1, 1], 0), (![-2, 1, -1, 1], 0), (![-1, -5, -2, 1], 0),
          (![-4, 0, -2, 2], 0), (![-4, 2, -2, 2], 0), (![0, -5, -5, 1], 0),
          (![-1, -8, -6, 1], 0), (![-6, 0, -3, 3], 0), (![-1, -9, -7, 1], 0),
          (![-1, -10, -7, 1], 0), (![-6, 3, -3, 3], 0), (![-2, -10, -4, 2], 0),
          (![-8, 0, -4, 4], 0), (![4, -5, -7, 1], 0), (![0, -13, -9, 1], 0),
          (![0, -8, -9, 1], 0), (![-2, -13, -10, 1], 0), (![2, -7, -9, 1], 0),
          (![1, -15, -10, 1], 0), (![-8, 4, -4, 4], 0), (![0, -10, -10, 2], 0),
          (![-1, -16, -11, 1], 0), (![-2, -9, -11, 1], 0), (![6, -15, -10, 1], 0),
          (![0, -17, -12, 1], 0), (![-3, -15, -6, 3], 0), (![-1, -19, -12, 1], 0),
          (![-2, -16, -12, 2], 0), (![-12, 0, -6, 6], 0), (![3, -20, -11, 1], 0),
          (![-2, -5, -11, 1], 0), (![4, -20, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 274. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -17, -14, 1], 0), (![1, -22, -12, 1], 0), (![1, -21, -14, 1], 0),
          (![-2, -18, -14, 2], 0), (![-2, -20, -14, 2], 0), (![-2, -21, -15, 1], 0),
          (![3, -16, -15, 1], 0), (![-14, 0, -7, 7], 0), (![-2, -20, -16, 1], 0),
          (![-1, -21, -16, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 274. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Witnesses :
    Fin 2 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block001Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative274_checked :
    ∀ b : Fin 2,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Block001_checked

/-- The checked finite certificate for representative 274. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative274 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative274_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative274Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative274_checked

/-- Escalation code for representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 6, 16)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, 0, -1, 1], 0), (![-1, -2, -2, 1], 0), (![-1, -1, -3, 1], 0),
          (![-2, 0, -2, 2], 0), (![-2, -4, -4, 2], 0), (![-2, -8, -5, 1], 0),
          (![-1, -9, -6, 1], 0), (![-3, 0, -3, 3], 0), (![1, -8, -7, 1], 0),
          (![0, -6, -7, 1], 0), (![-3, -6, -6, 3], 0), (![-2, -2, -6, 2], 0),
          (![-4, 0, -4, 4], 0), (![-2, -12, -9, 1], 0), (![7, -7, -7, 1], 0),
          (![-2, -7, -9, 1], 0), (![0, -14, -10, 1], 0), (![1, -14, -10, 1], 0),
          (![7, -13, -8, 1], 0), (![-4, -8, -8, 4], 0), (![-4, -16, -10, 2], 0),
          (![5, -15, -10, 1], 0), (![6, -16, -7, 1], 0), (![0, -16, -12, 1], 0),
          (![0, -18, -12, 1], 0), (![-3, -3, -9, 3], 0), (![-2, -14, -13, 1], 0),
          (![-2, -18, -12, 2], 0), (![-6, 0, -6, 6], 0), (![-2, -20, -13, 1], 0),
          (![-1, -21, -13, 1], 0), (![2, -11, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -11, -13, 1], 0), (![5, -21, -12, 1], 0), (![-2, -18, -15, 1], 0),
          (![2, -16, -14, 2], 0), (![0, -12, -14, 2], 0), (![1, -15, -15, 1], 0),
          (![5, -19, -15, 1], 0), (![-7, 0, -7, 7], 0), (![0, -22, -16, 1], 0),
          (![1, -22, -16, 1], 0), (![-1, -24, -16, 1], 0), (![-6, -12, -12, 6], 0),
          (![-4, -4, -12, 4], 0), (![1, -21, -17, 1], 0), (![-6, -24, -15, 3], 0),
          (![4, -25, -16, 1], 0), (![1, -16, -17, 1], 0), (![0, -26, -17, 1], 0),
          (![-1, -27, -17, 1], 0), (![-8, 0, -8, 8], 0), (![-4, -24, -18, 2], 0),
          (![3, -25, -18, 1], 0), (![1, -13, -17, 1], 0), (![4, -26, -18, 1], 0),
          (![2, -28, -18, 1], 0), (![7, -27, -17, 1], 0), (![-7, -14, -14, 7], 0),
          (![14, -14, -14, 2], 0), (![-4, -14, -18, 2], 0), (![-3, -27, -18, 3], 0),
          (![-1, -31, -18, 1], 0), (![-2, -28, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-9, 0, -9, 9], 0), (![1, -29, -20, 1], 0), (![1, -30, -20, 1], 0),
          (![0, -28, -20, 2], 0), (![2, -28, -20, 2], 0), (![-1, -29, -21, 1], 0),
          (![4, -24, -21, 1], 0), (![6, -30, -20, 1], 0), (![-1, -20, -21, 1], 0),
          (![4, -30, -21, 1], 0), (![1, -28, -22, 1], 0), (![14, -26, -16, 2], 0),
          (![-8, -16, -16, 8], 0), (![1, -31, -22, 1], 0), (![6, -32, -21, 1], 0),
          (![3, -24, -21, 3], 0), (![-2, -29, -23, 1], 0), (![-2, -30, -23, 1], 0),
          (![0, -18, -21, 3], 0), (![-8, -32, -20, 4], 0), (![10, -30, -20, 2], 0),
          (![-1, -23, -23, 1], 0), (![-1, -37, -17, 1], 0), (![4, -33, -23, 1], 0),
          (![-2, -32, -24, 1], 0), (![-1, -21, -23, 1], 0), (![3, -32, -24, 1], 0),
          (![12, -32, -14, 2], 0), (![0, -32, -24, 2], 0), (![4, -36, -23, 1], 0),
          (![9, -23, -23, 1], 0), (![-2, -31, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-11, 0, -11, 11], 0), (![-9, -18, -18, 9], 0), (![-2, -26, -25, 1], 0),
          (![0, -36, -24, 2], 0), (![-6, -6, -18, 6], 0), (![1, -25, -25, 1], 0),
          (![0, -24, -25, 1], 0), (![0, -32, -26, 1], 0), (![2, -34, -26, 1], 0),
          (![9, -39, -21, 1], 0), (![5, -32, -26, 1], 0), (![-4, -28, -26, 2], 0),
          (![-4, -36, -24, 4], 0), (![0, -40, -25, 1], 0), (![-1, -39, -26, 1], 0),
          (![-1, -32, -27, 1], 0), (![1, -36, -27, 1], 0), (![-1, -37, -27, 1], 0),
          (![0, -38, -27, 1], 0), (![-12, 0, -12, 12], 0), (![-4, -40, -26, 2], 0),
          (![-1, -27, -27, 1], 0), (![-6, -36, -27, 3], 0), (![-2, -35, -28, 1], 0),
          (![2, -36, -28, 1], 0), (![-1, -38, -28, 1], 0), (![9, -37, -27, 1], 0),
          (![-2, -42, -26, 2], 0), (![4, -22, -26, 2], 0), (![11, -31, -27, 1], 0),
          (![1, -43, -27, 1], 0), (![2, -41, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -41, -28, 1], 0), (![9, -36, -28, 1], 0), (![-1, -43, -28, 1], 0),
          (![8, -22, -26, 2], 0), (![10, -42, -24, 2], 0), (![21, -21, -21, 3], 0),
          (![15, -31, -27, 1], 0), (![-13, 0, -13, 13], 0), (![-6, -21, -27, 3], 0),
          (![-7, -7, -21, 7], 0), (![1, -40, -30, 1], 0), (![-4, -36, -30, 2], 0),
          (![4, -32, -28, 4], 0), (![3, -41, -30, 1], 0), (![5, -47, -26, 1], 0),
          (![6, -40, -30, 1], 0), (![0, -44, -30, 1], 0), (![-11, -22, -22, 11], 0),
          (![1, -37, -31, 1], 0), (![0, -24, -28, 4], 0), (![2, -30, -30, 2], 0),
          (![4, -40, -31, 1], 0), (![5, -45, -30, 1], 0), (![0, -42, -30, 3], 0),
          (![1, -32, -31, 1], 0), (![-1, -45, -31, 1], 0), (![3, -42, -30, 3], 0),
          (![10, -38, -30, 2], 0), (![-14, 0, -14, 14], 0), (![6, -32, -31, 1], 0),
          (![1, -47, -31, 1], 0), (![4, -42, -32, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -41, -32, 1], 0), (![5, -43, -32, 1], 0), (![1, -46, -32, 1], 0),
          (![0, -44, -32, 2], 0), (![2, -44, -32, 2], 0), (![-2, -40, -33, 1], 0),
          (![-2, -44, -33, 1], 0), (![2, -43, -33, 1], 0), (![-1, -36, -33, 1], 0),
          (![21, -39, -24, 3], 0), (![2, -46, -33, 1], 0), (![-2, -48, -32, 2], 0),
          (![-12, -24, -24, 12], 0), (![8, -40, -33, 1], 0), (![-1, -33, -33, 1], 0),
          (![-2, -42, -34, 1], 0), (![0, -51, -32, 1], 0), (![3, -42, -34, 1], 0),
          (![-2, -50, -33, 1], 0), (![-8, -8, -24, 8], 0), (![2, -42, -34, 2], 0),
          (![3, -47, -34, 1], 0), (![19, -35, -31, 1], 0), (![8, -42, -34, 1], 0),
          (![4, -51, -33, 1], 0), (![12, -46, -33, 1], 0), (![-2, -46, -35, 1], 0),
          (![-12, -48, -30, 6], 0), (![8, -50, -32, 2], 0), (![-2, -48, -35, 1], 0),
          (![15, -45, -30, 3], 0), (![0, -49, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![16, -48, -32, 1], 0), (![0, -50, -35, 1], 0), (![5, -49, -35, 1], 0),
          (![2, -32, -34, 2], 0), (![0, -52, -34, 2], 0), (![1, -35, -35, 1], 0),
          (![10, -40, -35, 1], 0), (![4, -45, -36, 1], 0), (![2, -49, -36, 1], 0),
          (![-1, -50, -36, 1], 0), (![-13, -26, -26, 13], 0), (![-2, -54, -34, 2], 0),
          (![-16, 0, -16, 16], 0), (![18, -48, -21, 3], 0), (![3, -25, -33, 1], 0),
          (![13, -48, -35, 1], 0), (![0, -48, -36, 3], 0), (![1, -43, -37, 1], 0),
          (![2, -42, -37, 1], 0), (![-8, -48, -36, 4], 0), (![6, -50, -36, 2], 0),
          (![6, -48, -37, 1], 0), (![2, -52, -37, 1], 0), (![2, -55, -36, 1], 0),
          (![6, -51, -37, 1], 0), (![0, -38, -37, 1], 0), (![-1, -48, -38, 1], 0),
          (![2, -26, -34, 2], 0), (![8, -52, -36, 2], 0), (![-1, -51, -38, 1], 0),
          (![0, -36, -37, 1], 0), (![0, -54, -36, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -56, -37, 1], 0), (![7, -48, -38, 1], 0), (![-9, -9, -27, 9], 0),
          (![4, -56, -36, 2], 0), (![14, -54, -34, 2], 0), (![6, -56, -37, 1], 0),
          (![3, -55, -38, 1], 0), (![-17, 0, -17, 17], 0), (![2, -56, -38, 1], 0),
          (![16, -46, -37, 1], 0), (![15, -51, -37, 1], 0), (![-14, -28, -28, 14], 0),
          (![28, -28, -28, 4], 0), (![13, -49, -38, 1], 0), (![2, -32, -37, 1], 0),
          (![2, -58, -38, 1], 0), (![4, -58, -38, 1], 0), (![-6, -42, -39, 3], 0),
          (![1, -50, -40, 1], 0), (![-8, -28, -36, 4], 0), (![-6, -54, -36, 6], 0),
          (![1, -61, -37, 1], 0), (![13, -55, -38, 1], 0), (![0, -55, -40, 1], 0),
          (![-2, -56, -40, 1], 0), (![5, -54, -40, 1], 0), (![3, -56, -40, 1], 0),
          (![-2, -62, -36, 2], 0), (![-4, -56, -40, 2], 0), (![17, -53, -38, 1], 0),
          (![-14, -56, -35, 7], 0), (![1, -52, -41, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -47, -41, 1], 0), (![-1, -55, -41, 1], 0), (![4, -54, -41, 1], 0),
          (![-18, 0, -18, 18], 0), (![2, -58, -40, 2], 0), (![1, -57, -41, 1], 0),
          (![-6, -60, -39, 3], 0), (![-2, -61, -40, 1], 0), (![6, -60, -40, 1], 0),
          (![-1, -59, -41, 1], 0), (![-1, -52, -42, 1], 0), (![2, -60, -40, 2], 0),
          (![0, -56, -40, 4], 0), (![2, -60, -41, 1], 0), (![-1, -57, -42, 1], 0),
          (![9, -44, -41, 1], 0), (![0, -58, -42, 1], 0), (![1, -58, -42, 1], 0),
          (![0, -62, -41, 1], 0), (![4, -56, -40, 4], 0), (![-2, -58, -42, 2], 0),
          (![-3, -63, -39, 3], 0), (![17, -61, -38, 1], 0), (![4, -39, -41, 1], 0),
          (![6, -33, -39, 3], 0), (![-2, -50, -43, 1], 0), (![-1, -62, -42, 1], 0),
          (![8, -48, -42, 2], 0), (![12, -60, -40, 2], 0), (![2, -48, -43, 1], 0),
          (![-2, -60, -43, 1], 0), (![7, -56, -43, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-19, 0, -19, 19], 0), (![-1, -61, -43, 1], 0), (![4, -46, -43, 1], 0),
          (![-2, -40, -42, 2], 0), (![8, -60, -42, 2], 0), (![-2, -44, -43, 1], 0),
          (![-1, -63, -43, 1], 0), (![12, -33, -39, 3], 0), (![0, -67, -41, 1], 0),
          (![1, -67, -41, 1], 0), (![15, -63, -36, 3], 0), (![2, -56, -44, 2], 0),
          (![28, -52, -32, 4], 0), (![7, -63, -43, 1], 0), (![7, -43, -43, 1], 0),
          (![6, -66, -42, 1], 0), (![2, -41, -43, 1], 0), (![17, -39, -41, 1], 0),
          (![-2, -58, -45, 1], 0), (![-16, -32, -32, 16], 0), (![2, -62, -44, 2], 0),
          (![0, -60, -45, 1], 0), (![0, -32, -41, 1], 0), (![6, -55, -45, 1], 0),
          (![5, -60, -45, 1], 0), (![-6, -54, -45, 3], 0), (![8, -58, -45, 1], 0),
          (![12, -64, -42, 2], 0), (![6, -48, -42, 6], 0), (![0, -64, -45, 1], 0),
          (![18, -60, -43, 1], 0), (![10, -59, -45, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -64, -45, 1], 0), (![-1, -60, -46, 1], 0), (![-2, -66, -45, 1], 0),
          (![-4, -58, -46, 2], 0), (![-4, -60, -46, 2], 0), (![1, -45, -45, 1], 0),
          (![7, -59, -46, 1], 0), (![-1, -36, -43, 1], 0), (![2, -64, -46, 1], 0),
          (![8, -46, -45, 1], 0), (![9, -60, -46, 1], 0), (![0, -36, -42, 6], 0),
          (![-16, -64, -40, 8], 0), (![-7, -63, -42, 7], 0), (![3, -45, -45, 3], 0),
          (![0, -61, -47, 1], 0), (![4, -57, -47, 1], 0), (![2, -62, -47, 1], 0),
          (![-11, -11, -33, 11], 0), (![20, -60, -40, 4], 0), (![-2, -46, -46, 2], 0),
          (![2, -52, -47, 1], 0), (![1, -51, -47, 1], 0), (![6, -53, -47, 1], 0),
          (![20, -55, -45, 1], 0), (![10, -58, -47, 1], 0), (![-17, -34, -34, 17], 0),
          (![-2, -74, -34, 2], 0), (![8, -66, -46, 2], 0), (![15, -57, -45, 3], 0),
          (![0, -48, -47, 1], 0), (![-2, -64, -48, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block011Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-21, 0, -21, 21], 0), (![3, -64, -48, 1], 0), (![-1, -66, -48, 1], 0),
          (![-4, -64, -48, 2], 0), (![-2, -42, -46, 2], 0), (![10, -40, -45, 1], 0),
          (![15, -67, -46, 1], 0), (![8, -64, -48, 1], 0), (![2, -68, -48, 1], 0),
          (![7, -66, -48, 1], 0), (![-2, -62, -49, 1], 0), (![6, -64, -48, 2], 0),
          (![24, -64, -28, 4], 0), (![2, -72, -47, 1], 0), (![3, -57, -49, 1], 0),
          (![0, -66, -48, 3], 0), (![-2, -67, -49, 1], 0), (![-1, -71, -48, 1], 0),
          (![3, -66, -48, 3], 0), (![0, -64, -48, 4], 0), (![8, -72, -46, 2], 0),
          (![11, -71, -47, 1], 0), (![-2, -52, -49, 1], 0), (![12, -68, -48, 1], 0),
          (![3, -52, -49, 1], 0), (![-1, -73, -48, 1], 0), (![1, -64, -50, 1], 0),
          (![18, -46, -46, 2], 0), (![-4, -62, -50, 2], 0), (![19, -67, -47, 1], 0),
          (![5, -65, -50, 1], 0), (![-2, -68, -50, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block011_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 11
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block012Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -72, -49, 1], 0), (![-3, -72, -48, 3], 0), (![13, -67, -49, 1], 0),
          (![-22, 0, -22, 22], 0), (![-18, -36, -36, 18], 0), (![5, -69, -50, 1], 0),
          (![8, -72, -49, 1], 0), (![8, -68, -50, 1], 0), (![-1, -64, -51, 1], 0),
          (![-1, -65, -51, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block012_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code 12
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Witnesses :
    Fin 13 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block010Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block011Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block012Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative275_checked :
    ∀ b : Fin 13,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block010_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block011_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Block012_checked

/-- The checked finite certificate for representative 275. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative275 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative275_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative275Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative275_checked

/-- Escalation code for representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 6, 17)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -2, -1, 1], 0), (![-1, -3, -2, 1], 0), (![-1, -5, -4, 1], 0),
          (![-4, -4, -2, 2], 0), (![-2, -6, -4, 2], 0), (![-2, -3, -5, 1], 0),
          (![3, -8, -5, 1], 0), (![-6, -6, -3, 3], 0), (![-1, -11, -7, 1], 0),
          (![-2, -5, -7, 1], 0), (![-3, -9, -6, 3], 0), (![-2, -10, -8, 2], 0),
          (![-8, -8, -4, 4], 0), (![1, -12, -9, 1], 0), (![0, -7, -9, 1], 0),
          (![-2, -13, -10, 1], 0), (![0, -15, -10, 1], 0), (![1, -15, -10, 1], 0),
          (![0, -17, -9, 1], 0), (![-4, -12, -8, 4], 0), (![-4, -6, -10, 2], 0),
          (![-2, 1, -7, 1], 0), (![3, -18, -10, 1], 0), (![2, -16, -12, 1], 0),
          (![-2, -19, -12, 1], 0), (![-3, -15, -12, 3], 0), (![0, -13, -13, 1], 0),
          (![6, -16, -10, 2], 0), (![-12, -12, -6, 6], 0), (![0, -11, -13, 1], 0),
          (![-1, -20, -14, 1], 0), (![2, -19, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -19, -14, 1], 0), (![5, -17, -14, 1], 0), (![-2, -21, -15, 1], 0),
          (![-2, -22, -14, 2], 0), (![-4, -10, -14, 2], 0), (![-2, -23, -15, 1], 0),
          (![6, -19, -15, 1], 0), (![-14, -14, -7, 7], 0), (![2, -25, -14, 1], 0),
          (![3, -22, -16, 1], 0), (![5, -24, -15, 1], 0), (![-6, -18, -12, 6], 0),
          (![-4, -20, -16, 4], 0), (![2, -23, -17, 1], 0), (![-6, -9, -15, 3], 0),
          (![4, -18, -17, 1], 0), (![0, -23, -18, 1], 0), (![1, -23, -18, 1], 0),
          (![7, -18, -17, 1], 0), (![-16, -16, -8, 8], 0), (![2, -24, -18, 2], 0),
          (![7, -16, -17, 1], 0), (![1, -22, -19, 1], 0), (![2, -24, -19, 1], 0),
          (![-1, -19, -19, 1], 0), (![4, -25, -19, 1], 0), (![-7, -21, -14, 7], 0),
          (![0, -14, -18, 2], 0), (![-4, -26, -20, 2], 0), (![9, -24, -15, 3], 0),
          (![4, -31, -17, 1], 0), (![0, -29, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-18, -18, -9, 9], 0), (![1, -30, -20, 1], 0), (![5, -29, -20, 1], 0),
          (![0, -30, -20, 2], 0), (![2, -30, -20, 2], 0), (![-1, -8, -17, 1], 0),
          (![9, -30, -19, 1], 0), (![-2, -33, -20, 1], 0), (![-2, -29, -22, 1], 0),
          (![3, -33, -20, 1], 0), (![-1, -31, -22, 1], 0), (![0, -34, -18, 2], 0),
          (![-8, -24, -16, 8], 0), (![2, -35, -19, 1], 0), (![7, -28, -22, 1], 0),
          (![-3, -33, -21, 3], 0), (![1, -31, -23, 1], 0), (![-1, -32, -23, 1], 0),
          (![-6, -15, -21, 3], 0), (![-8, -12, -20, 4], 0), (![-4, 2, -14, 2], 0),
          (![-1, -22, -23, 1], 0), (![7, -36, -17, 1], 0), (![0, -32, -24, 1], 0),
          (![4, -30, -24, 1], 0), (![-1, -34, -24, 1], 0), (![-1, -35, -24, 1], 0),
          (![6, -36, -20, 2], 0), (![4, -32, -24, 2], 0), (![-2, -31, -25, 1], 0),
          (![1, -38, -23, 1], 0), (![0, -34, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-22, -22, -11, 11], 0), (![-9, -27, -18, 9], 0), (![0, -25, -25, 1], 0),
          (![-4, -38, -24, 2], 0), (![-6, -30, -24, 6], 0), (![1, -24, -25, 1], 0),
          (![3, -32, -26, 1], 0), (![4, -39, -24, 1], 0), (![-2, -37, -26, 1], 0),
          (![10, -29, -25, 1], 0), (![3, -37, -26, 1], 0), (![0, -26, -26, 2], 0),
          (![12, -32, -20, 4], 0), (![-2, -35, -27, 1], 0), (![2, -31, -27, 1], 0),
          (![2, -36, -27, 1], 0), (![4, -36, -27, 1], 0), (![-1, -28, -27, 1], 0),
          (![13, -26, -25, 1], 0), (![-24, -24, -12, 12], 0), (![0, -22, -26, 2], 0),
          (![-1, -26, -27, 1], 0), (![3, -36, -27, 3], 0), (![0, -38, -28, 1], 0),
          (![4, -37, -28, 1], 0), (![5, -36, -28, 1], 0), (![5, -38, -28, 1], 0),
          (![-2, -40, -28, 2], 0), (![4, -38, -28, 2], 0), (![2, -43, -27, 1], 0),
          (![2, -35, -29, 1], 0), (![-1, -39, -29, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -34, -29, 1], 0), (![1, -43, -28, 1], 0), (![-1, -30, -29, 1], 0),
          (![8, -38, -28, 2], 0), (![10, -34, -28, 2], 0), (![0, -21, -27, 3], 0),
          (![7, -40, -29, 1], 0), (![-26, -26, -13, 13], 0), (![-6, -39, -30, 3], 0),
          (![-7, -35, -28, 7], 0), (![3, -41, -30, 1], 0), (![-4, -42, -30, 2], 0),
          (![-4, -44, -28, 4], 0), (![11, -32, -29, 1], 0), (![1, -44, -30, 1], 0),
          (![10, -42, -29, 1], 0), (![0, -45, -30, 1], 0), (![-11, -33, -22, 11], 0),
          (![4, -25, -29, 1], 0), (![-8, -20, -28, 4], 0), (![-4, -46, -30, 2], 0),
          (![3, -46, -30, 1], 0), (![6, -47, -29, 1], 0), (![0, -45, -30, 3], 0),
          (![-2, -40, -32, 1], 0), (![-1, -41, -32, 1], 0), (![3, -45, -30, 3], 0),
          (![12, -38, -30, 2], 0), (![-28, -28, -14, 14], 0), (![9, -24, -29, 1], 0),
          (![15, -40, -30, 1], 0), (![2, -50, -29, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -46, -32, 1], 0), (![7, -43, -32, 1], 0), (![-1, -42, -33, 1], 0),
          (![4, -50, -28, 2], 0), (![6, -44, -32, 2], 0), (![5, -50, -30, 1], 0),
          (![1, -36, -33, 1], 0), (![0, -46, -33, 1], 0), (![-1, -47, -33, 1], 0),
          (![0, -51, -27, 3], 0), (![5, -46, -33, 1], 0), (![10, -48, -30, 2], 0),
          (![-12, -36, -24, 12], 0), (![-1, -44, -34, 1], 0), (![-1, -32, -33, 1], 0),
          (![2, -45, -34, 1], 0), (![0, -47, -34, 1], 0), (![1, -47, -34, 1], 0),
          (![-1, -54, -29, 1], 0), (![-8, -40, -32, 8], 0), (![4, -46, -34, 2], 0),
          (![7, -32, -33, 1], 0), (![-2, -43, -35, 1], 0), (![0, -44, -35, 1], 0),
          (![0, -40, -35, 1], 0), (![1, -40, -35, 1], 0), (![5, -44, -35, 1], 0),
          (![-12, -18, -30, 6], 0), (![8, -36, -34, 2], 0), (![3, -38, -35, 1], 0),
          (![-6, 3, -21, 3], 0), (![-2, -36, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -27, -33, 1], 0), (![3, -36, -35, 1], 0), (![10, -45, -35, 1], 0),
          (![0, -46, -36, 2], 0), (![2, -46, -36, 2], 0), (![1, -34, -35, 1], 0),
          (![6, -35, -35, 1], 0), (![8, -36, -35, 1], 0), (![13, -43, -35, 1], 0),
          (![5, -26, -33, 1], 0), (![-13, -39, -26, 13], 0), (![14, -36, -34, 2], 0),
          (![-32, -32, -16, 16], 0), (![9, -54, -30, 3], 0), (![2, -43, -37, 1], 0),
          (![-2, -50, -37, 1], 0), (![6, -48, -36, 3], 0), (![2, -41, -37, 1], 0),
          (![4, -41, -37, 1], 0), (![4, -48, -36, 4], 0), (![14, -32, -34, 2], 0),
          (![15, -50, -35, 1], 0), (![9, -48, -37, 1], 0), (![-2, -54, -37, 1], 0),
          (![2, -47, -38, 1], 0), (![3, -54, -37, 1], 0), (![1, -51, -38, 1], 0),
          (![2, -44, -38, 2], 0), (![4, -48, -38, 2], 0), (![-1, -56, -37, 1], 0),
          (![-2, -35, -37, 1], 0), (![-6, -57, -36, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -35, -37, 1], 0), (![5, -53, -38, 1], 0), (![-9, -45, -36, 9], 0),
          (![-2, -38, -38, 2], 0), (![8, -50, -38, 2], 0), (![1, -56, -38, 1], 0),
          (![8, -35, -37, 1], 0), (![-34, -34, -17, 17], 0), (![4, -44, -39, 1], 0),
          (![5, -52, -39, 1], 0), (![11, -53, -38, 1], 0), (![-14, -42, -28, 14], 0),
          (![0, -28, -36, 4], 0), (![4, -55, -39, 1], 0), (![7, -54, -39, 1], 0),
          (![-2, -51, -40, 1], 0), (![-2, -53, -40, 1], 0), (![0, -39, -39, 3], 0),
          (![1, -54, -40, 1], 0), (![-8, -52, -40, 4], 0), (![18, -48, -30, 6], 0),
          (![-2, -63, -35, 1], 0), (![2, -59, -39, 1], 0), (![6, -54, -40, 1], 0),
          (![6, -55, -40, 1], 0), (![-1, -60, -39, 1], 0), (![10, -57, -39, 1], 0),
          (![8, -62, -34, 2], 0), (![0, -58, -40, 2], 0), (![-2, -47, -41, 1], 0),
          (![-14, -21, -35, 7], 0), (![3, -47, -41, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -60, -40, 1], 0), (![-2, -57, -41, 1], 0), (![13, -53, -40, 1], 0),
          (![-36, -36, -18, 18], 0), (![2, -60, -40, 2], 0), (![8, -47, -41, 1], 0),
          (![0, -33, -39, 3], 0), (![-2, -42, -41, 1], 0), (![-2, -55, -42, 1], 0),
          (![3, -42, -41, 1], 0), (![3, -55, -42, 1], 0), (![10, -58, -40, 2], 0),
          (![0, -60, -40, 4], 0), (![-1, -58, -42, 1], 0), (![11, -62, -39, 1], 0),
          (![-2, -59, -42, 1], 0), (![8, -55, -42, 1], 0), (![3, -59, -42, 1], 0),
          (![4, -65, -39, 1], 0), (![4, -60, -40, 4], 0), (![-2, -16, -34, 2], 0),
          (![-3, -60, -42, 3], 0), (![9, -58, -42, 1], 0), (![4, -52, -43, 1], 0),
          (![6, -57, -42, 3], 0), (![1, -48, -43, 1], 0), (![7, -52, -43, 1], 0),
          (![18, -60, -38, 2], 0), (![-4, -66, -40, 2], 0), (![1, -46, -43, 1], 0),
          (![7, -30, -39, 1], 0), (![5, -67, -39, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-38, -38, -19, 19], 0), (![-1, -55, -44, 1], 0), (![1, -57, -44, 1], 0),
          (![-4, -58, -44, 2], 0), (![6, -66, -40, 2], 0), (![0, -43, -43, 1], 0),
          (![7, -62, -43, 1], 0), (![12, -57, -42, 3], 0), (![4, -60, -44, 1], 0),
          (![10, -61, -43, 1], 0), (![15, -51, -42, 3], 0), (![-2, -62, -44, 2], 0),
          (![0, -68, -36, 4], 0), (![7, -66, -42, 1], 0), (![0, -55, -45, 1], 0),
          (![-2, -58, -45, 1], 0), (![1, -59, -45, 1], 0), (![3, -58, -45, 1], 0),
          (![-2, -61, -45, 1], 0), (![-16, -48, -32, 16], 0), (![4, -70, -38, 2], 0),
          (![5, -60, -45, 1], 0), (![-2, -63, -45, 1], 0), (![8, -58, -45, 1], 0),
          (![3, -63, -45, 1], 0), (![-6, -63, -45, 3], 0), (![6, -49, -45, 1], 0),
          (![14, -56, -44, 2], 0), (![-6, -66, -42, 6], 0), (![5, -64, -45, 1], 0),
          (![8, -63, -45, 1], 0), (![-2, -66, -45, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -71, -40, 1], 0), (![0, -45, -45, 1], 0), (![-1, -69, -44, 1], 0),
          (![2, -62, -46, 2], 0), (![-2, -64, -46, 2], 0), (![1, -44, -45, 1], 0),
          (![11, -64, -45, 1], 0), (![8, -66, -45, 1], 0), (![13, -63, -45, 1], 0),
          (![7, -69, -44, 1], 0), (![-1, -56, -47, 1], 0), (![-12, -30, -42, 6], 0),
          (![-16, -24, -40, 8], 0), (![21, -56, -35, 7], 0), (![-6, -69, -45, 3], 0),
          (![-2, -64, -47, 1], 0), (![20, -62, -44, 1], 0), (![-2, -65, -47, 1], 0),
          (![-11, -55, -44, 11], 0), (![-8, 4, -28, 4], 0), (![-2, -44, -46, 2], 0),
          (![4, -51, -47, 1], 0), (![3, -50, -47, 1], 0), (![8, -64, -47, 1], 0),
          (![0, -61, -48, 1], 0), (![-1, -62, -48, 1], 0), (![-17, -51, -34, 17], 0),
          (![14, -72, -34, 2], 0), (![0, -64, -48, 2], 0), (![18, -57, -45, 3], 0),
          (![13, -54, -47, 1], 0), (![0, -66, -48, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block011Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-42, -42, -21, 21], 0), (![-1, -67, -48, 1], 0), (![5, -66, -48, 1], 0),
          (![8, -60, -48, 2], 0), (![-2, -68, -48, 2], 0), (![2, -71, -47, 1], 0),
          (![-1, -60, -49, 1], 0), (![-1, -59, -49, 1], 0), (![6, -68, -48, 1], 0),
          (![0, -57, -49, 1], 0), (![2, -65, -49, 1], 0), (![-2, -70, -48, 2], 0),
          (![12, -72, -40, 4], 0), (![0, -67, -49, 1], 0), (![4, -55, -49, 1], 0),
          (![6, -75, -42, 3], 0), (![4, -54, -49, 1], 0), (![-1, -72, -48, 1], 0),
          (![9, -66, -48, 3], 0), (![8, -64, -48, 4], 0), (![-4, -62, -50, 2], 0),
          (![10, -75, -45, 1], 0), (![1, -64, -50, 1], 0), (![0, -65, -50, 1], 0),
          (![10, -71, -48, 1], 0), (![-1, -50, -49, 1], 0), (![5, -65, -50, 1], 0),
          (![2, -76, -46, 2], 0), (![0, -68, -50, 2], 0), (![3, -68, -50, 1], 0),
          (![5, -72, -49, 1], 0), (![20, -61, -48, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block011_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 11
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block012Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![16, -62, -49, 1], 0), (![15, -72, -45, 3], 0), (![-1, -74, -49, 1], 0),
          (![-44, -44, -22, 22], 0), (![-18, -54, -36, 18], 0), (![0, -47, -49, 1], 0),
          (![-2, -67, -51, 1], 0), (![-1, -75, -49, 1], 0), (![3, -67, -51, 1], 0),
          (![7, -74, -49, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block012_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code 12
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Witnesses :
    Fin 13 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block010Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block011Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block012Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative276_checked :
    ∀ b : Fin 13,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block010_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block011_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Block012_checked

/-- The checked finite certificate for representative 276. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative276 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative276_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative276Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative276_checked

/-- Escalation code for representative 277. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 6, 18)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative277_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 277. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-2, -2, -2, 1], 0), (![1, -1, -1, 1], 0), (![-1, -6, -4, 1], 0),
          (![-4, -4, -4, 2], 0), (![2, -2, -2, 2], 0), (![-1, -7, -6, 1], 0),
          (![0, -10, -5, 1], 0), (![-6, -6, -6, 3], 0), (![6, -5, -5, 1], 0),
          (![-1, -10, -8, 1], 0), (![3, -3, -3, 3], 0), (![-2, -12, -8, 2], 0),
          (![-8, -8, -8, 4], 0), (![-2, -14, -9, 1], 0), (![5, -13, -6, 1], 0),
          (![0, -14, -10, 1], 0), (![-2, -16, -10, 1], 0), (![2, -16, -9, 1], 0),
          (![0, -16, -11, 1], 0), (![4, -4, -4, 4], 0), (![-2, -14, -12, 2], 0),
          (![0, -18, -11, 1], 0), (![1, -19, -10, 1], 0), (![6, -11, -11, 1], 0),
          (![-1, -14, -13, 1], 0), (![-3, -18, -12, 3], 0), (![0, -12, -13, 1], 0),
          (![0, -20, -10, 2], 0), (![-12, -12, -12, 6], 0), (![9, -17, -11, 1], 0),
          (![-1, -21, -14, 1], 0), (![4, -18, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 277. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -19, -15, 1], 0), (![-2, -16, -15, 1], 0), (![1, -15, -15, 1], 0),
          (![12, -10, -10, 2], 0), (![-2, -20, -16, 2], 0), (![7, -21, -14, 1], 0),
          (![3, -13, -15, 1], 0), (![-14, -14, -14, 7], 0), (![4, -22, -16, 1], 0),
          (![5, -21, -16, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 277. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Witnesses :
    Fin 2 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block001Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative277_checked :
    ∀ b : Fin 2,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Block001_checked

/-- The checked finite certificate for representative 277. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative277 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative277_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative277Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative277_checked

/-- Escalation code for representative 278. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (10, 7, 14)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative278_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 278. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![-1, -1, -1, 1], 0), (![0, -2, -1, 1], 0), (![0, -5, -3, 1], 0),
          (![-2, -2, -2, 2], 0), (![0, -4, -2, 2], 0), (![0, -7, -5, 1], 0),
          (![-1, -6, -6, 1], 0), (![-3, -3, -3, 3], 0), (![-1, -11, -6, 1], 0),
          (![0, -10, -7, 1], 0), (![0, -6, -3, 3], 0), (![0, -10, -6, 2], 0),
          (![-4, -4, -4, 4], 0), (![-1, -6, -8, 1], 0), (![2, -11, -9, 1], 0),
          (![1, -5, -8, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 278. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative278_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Block000_checked

/-- The checked finite certificate for representative 278. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative278 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative278_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative278Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative278_checked

end Freely290
