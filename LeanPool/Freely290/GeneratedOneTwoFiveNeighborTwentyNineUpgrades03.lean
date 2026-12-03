/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationCore

/-! # Generated one two five neighbor twenty nine upgrades 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- Escalation code for representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 2, 21)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, 0, -1, 1], 0), (![2, 1, -1, 1], 0), (![2, -3, -1, 1], 0), (![2, 0, -2, 2], 0),
          (![4, 2, -2, 2], 0), (![0, -7, -5, 1], 0), (![1, -1, -5, 1], 0),
          (![3, 0, -3, 3], 0), (![2, -6, -7, 1], 0), (![0, -9, -3, 1], 0),
          (![6, 3, -3, 3], 0), (![4, -6, -2, 2], 0), (![4, 0, -4, 4], 0),
          (![0, -11, -9, 1], 0), (![1, -13, -9, 1], 0), (![0, -6, -9, 1], 0),
          (![3, -11, -10, 1], 0), (![11, -1, -5, 1], 0), (![8, -9, -9, 1], 0),
          (![8, 4, -4, 4], 0), (![0, -14, -10, 2], 0), (![2, -9, -11, 1], 0),
          (![1, -17, -11, 1], 0), (![6, -10, -11, 1], 0), (![2, -18, -11, 1], 0),
          (![6, -9, -3, 3], 0), (![0, -13, -13, 1], 0), (![2, -2, -10, 2], 0),
          (![6, 0, -6, 6], 0), (![0, -19, -13, 1], 0), (![4, -19, -13, 1], 0),
          (![1, -18, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -19, -14, 1], 0), (![4, -9, -13, 1], 0), (![0, -17, -15, 1], 0),
          (![4, -12, -14, 2], 0), (![0, -18, -6, 2], 0), (![1, -21, -15, 1], 0),
          (![4, -23, -13, 1], 0), (![7, 0, -7, 7], 0), (![3, -20, -16, 1], 0),
          (![1, -11, -15, 1], 0), (![8, -21, -15, 1], 0), (![12, 6, -6, 6], 0),
          (![8, -12, -4, 4], 0), (![2, -21, -17, 1], 0), (![0, -21, -15, 3], 0),
          (![2, -16, -17, 1], 0), (![7, -24, -16, 1], 0), (![7, -21, -17, 1], 0),
          (![2, -27, -13, 1], 0), (![8, 0, -8, 8], 0), (![0, -22, -18, 2], 0),
          (![4, -7, -15, 1], 0), (![15, -15, -15, 1], 0), (![7, -26, -17, 1], 0),
          (![3, -24, -19, 1], 0), (![1, -19, -19, 1], 0), (![14, 7, -7, 7], 0),
          (![2, -26, -18, 2], 0), (![0, -12, -18, 2], 0), (![3, -3, -15, 3], 0),
          (![1, -29, -19, 1], 0), (![0, -27, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, 0, -9, 9], 0), (![2, -31, -17, 1], 0), (![14, -27, -15, 1], 0),
          (![6, -22, -20, 2], 0), (![22, -2, -10, 2], 0), (![3, -27, -21, 1], 0),
          (![2, -29, -21, 1], 0), (![1, -20, -21, 1], 0), (![3, -30, -21, 1], 0),
          (![2, -19, -21, 1], 0), (![7, -29, -21, 1], 0), (![16, -18, -18, 2], 0),
          (![16, 8, -8, 8], 0), (![1, -17, -21, 1], 0), (![2, -33, -21, 1], 0),
          (![6, -18, -21, 3], 0), (![0, -28, -23, 1], 0), (![0, -29, -23, 1], 0),
          (![0, -27, -9, 3], 0), (![0, -28, -20, 4], 0), (![4, -18, -22, 2], 0),
          (![4, -23, -23, 1], 0), (![6, -9, -19, 1], 0), (![12, -18, -21, 1], 0),
          (![0, -31, -24, 1], 0), (![16, -25, -21, 1], 0), (![2, -35, -23, 1], 0),
          (![2, -34, -22, 2], 0), (![12, -20, -22, 2], 0), (![4, -19, -23, 1], 0),
          (![7, -35, -23, 1], 0), (![0, -30, -25, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, 0, -11, 11], 0), (![18, 9, -9, 9], 0), (![0, -25, -25, 1], 0),
          (![4, -36, -22, 2], 0), (![12, -18, -6, 6], 0), (![4, -35, -25, 1], 0),
          (![0, -39, -23, 1], 0), (![1, -32, -26, 1], 0), (![2, -34, -26, 1], 0),
          (![4, -37, -25, 1], 0), (![9, -35, -25, 1], 0), (![0, -26, -26, 2], 0),
          (![4, -4, -20, 4], 0), (![7, -15, -23, 1], 0), (![6, -21, -25, 1], 0),
          (![2, -38, -26, 1], 0), (![5, -20, -25, 1], 0), (![8, -21, -25, 1], 0),
          (![4, -13, -23, 1], 0), (![12, 0, -12, 12], 0), (![0, -38, -26, 2], 0),
          (![16, -31, -25, 1], 0), (![0, -33, -27, 3], 0), (![0, -34, -28, 1], 0),
          (![4, -34, -28, 1], 0), (![0, -17, -25, 1], 0), (![4, -17, -25, 1], 0),
          (![8, -38, -26, 2], 0), (![2, -36, -28, 2], 0), (![20, -19, -23, 1], 0),
          (![19, -27, -25, 1], 0), (![16, -35, -26, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -34, -29, 1], 0), (![3, -33, -29, 1], 0), (![1, -39, -29, 1], 0),
          (![6, -38, -28, 2], 0), (![8, -18, -26, 2], 0), (![3, -39, -27, 3], 0),
          (![5, -45, -25, 1], 0), (![13, 0, -13, 13], 0), (![0, -18, -27, 3], 0),
          (![14, -21, -7, 7], 0), (![1, -43, -29, 1], 0), (![0, -34, -30, 2], 0),
          (![8, -24, -28, 4], 0), (![9, -41, -29, 1], 0), (![10, -41, -29, 1], 0),
          (![12, -42, -28, 1], 0), (![5, -42, -30, 1], 0), (![22, 11, -11, 11], 0),
          (![1, -35, -31, 1], 0), (![0, -36, -12, 4], 0), (![2, -42, -30, 2], 0),
          (![2, -33, -31, 1], 0), (![7, -39, -31, 1], 0), (![9, -33, -30, 3], 0),
          (![6, -42, -31, 1], 0), (![7, -33, -31, 1], 0), (![33, -3, -15, 3], 0),
          (![8, -46, -26, 2], 0), (![14, 0, -14, 14], 0), (![2, -29, -31, 1], 0),
          (![6, -45, -31, 1], 0), (![14, -42, -30, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -41, -32, 1], 0), (![1, -47, -31, 1], 0), (![1, -27, -31, 1], 0),
          (![6, -40, -32, 2], 0), (![2, -22, -30, 2], 0), (![0, -39, -33, 1], 0),
          (![0, -43, -33, 1], 0), (![4, -38, -33, 1], 0), (![7, -46, -32, 1], 0),
          (![24, -27, -27, 3], 0), (![7, -37, -33, 1], 0), (![16, -42, -30, 2], 0),
          (![24, 12, -12, 12], 0), (![7, -35, -33, 1], 0), (![5, -33, -33, 1], 0),
          (![0, -41, -34, 1], 0), (![1, -44, -34, 1], 0), (![13, -27, -31, 1], 0),
          (![0, -49, -33, 1], 0), (![16, -24, -8, 8], 0), (![4, -42, -34, 2], 0),
          (![5, -49, -33, 1], 0), (![7, -23, -31, 1], 0), (![1, -48, -34, 1], 0),
          (![7, -30, -33, 1], 0), (![4, -29, -33, 1], 0), (![0, -45, -35, 1], 0),
          (![0, -42, -30, 6], 0), (![4, -32, -34, 2], 0), (![0, -47, -35, 1], 0),
          (![6, -27, -33, 3], 0), (![6, -46, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -36, -35, 1], 0), (![0, -53, -33, 1], 0), (![4, -53, -33, 1], 0),
          (![14, -48, -32, 2], 0), (![14, -42, -34, 2], 0), (![9, -37, -35, 1], 0),
          (![3, -51, -35, 1], 0), (![3, -47, -36, 1], 0), (![7, -44, -36, 1], 0),
          (![6, -51, -35, 1], 0), (![26, 13, -13, 13], 0), (![4, -54, -26, 2], 0),
          (![16, 0, -16, 16], 0), (![3, -51, -33, 3], 0), (![3, -31, -35, 1], 0),
          (![11, -45, -36, 1], 0), (![18, -30, -33, 3], 0), (![6, -31, -35, 1], 0),
          (![14, -35, -35, 1], 0), (![0, -44, -36, 4], 0), (![8, -14, -30, 2], 0),
          (![4, -55, -35, 1], 0), (![12, -55, -33, 1], 0), (![7, -53, -36, 1], 0),
          (![3, -56, -35, 1], 0), (![19, -45, -35, 1], 0), (![9, -55, -35, 1], 0),
          (![30, -30, -30, 2], 0), (![14, -52, -34, 2], 0), (![9, -57, -25, 1], 0),
          (![0, -27, -35, 1], 0), (![6, -54, -33, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -52, -38, 1], 0), (![5, -27, -35, 1], 0), (![18, -27, -9, 9], 0),
          (![6, -48, -38, 2], 0), (![2, -38, -38, 2], 0), (![10, -57, -35, 1], 0),
          (![1, -49, -39, 1], 0), (![17, 0, -17, 17], 0), (![3, -44, -39, 1], 0),
          (![1, -43, -39, 1], 0), (![5, -51, -39, 1], 0), (![28, 14, -14, 14], 0),
          (![4, -52, -36, 4], 0), (![14, -57, -35, 1], 0), (![5, -41, -39, 1], 0),
          (![10, -46, -39, 1], 0), (![6, -54, -39, 1], 0), (![0, -39, -39, 3], 0),
          (![3, -61, -35, 1], 0), (![0, -24, -36, 4], 0), (![6, -6, -30, 6], 0),
          (![10, -41, -39, 1], 0), (![8, -39, -39, 1], 0), (![6, -38, -39, 1], 0),
          (![0, -55, -40, 1], 0), (![14, -51, -39, 1], 0), (![19, -57, -35, 1], 0),
          (![2, -58, -38, 2], 0), (![0, -54, -40, 2], 0), (![3, -59, -39, 1], 0),
          (![0, -49, -35, 7], 0), (![1, -52, -41, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -56, -40, 1], 0), (![16, -53, -39, 1], 0), (![1, -55, -41, 1], 0),
          (![18, 0, -18, 18], 0), (![4, -62, -34, 2], 0), (![6, -45, -41, 1], 0),
          (![0, -57, -39, 3], 0), (![0, -60, -40, 1], 0), (![3, -42, -41, 1], 0),
          (![31, -41, -35, 1], 0), (![12, -49, -41, 1], 0), (![28, -54, -30, 2], 0),
          (![12, -44, -40, 4], 0), (![11, -55, -41, 1], 0), (![3, -63, -39, 1], 0),
          (![2, -56, -42, 1], 0), (![6, -40, -41, 1], 0), (![2, -39, -41, 1], 0),
          (![5, -31, -39, 1], 0), (![44, -4, -20, 4], 0), (![6, -54, -42, 2], 0),
          (![12, -57, -39, 3], 0), (![17, -49, -41, 1], 0), (![12, -51, -42, 1], 0),
          (![3, -54, -42, 3], 0), (![0, -49, -43, 1], 0), (![4, -49, -43, 1], 0),
          (![4, -58, -42, 2], 0), (![2, -40, -42, 2], 0), (![7, -55, -43, 1], 0),
          (![0, -59, -43, 1], 0), (![5, -58, -43, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, 0, -19, 19], 0), (![5, -59, -43, 1], 0), (![11, -37, -41, 1], 0),
          (![6, -60, -42, 2], 0), (![4, -38, -42, 2], 0), (![0, -43, -43, 1], 0),
          (![4, -43, -43, 1], 0), (![9, -57, -42, 3], 0), (![3, -58, -44, 1], 0),
          (![8, -65, -41, 1], 0), (![12, -27, -39, 3], 0), (![14, -58, -42, 2], 0),
          (![32, -36, -36, 4], 0), (![33, -17, -31, 1], 0), (![3, -67, -41, 1], 0),
          (![4, -61, -44, 1], 0), (![17, -50, -43, 1], 0), (![9, -63, -43, 1], 0),
          (![0, -57, -45, 1], 0), (![32, 16, -16, 16], 0), (![2, -34, -42, 2], 0),
          (![3, -51, -45, 1], 0), (![16, -35, -41, 1], 0), (![4, -50, -45, 1], 0),
          (![5, -60, -45, 1], 0), (![0, -51, -45, 3], 0), (![10, -55, -45, 1], 0),
          (![4, -66, -42, 2], 0), (![12, -36, -42, 6], 0), (![4, -47, -45, 1], 0),
          (![11, -51, -45, 1], 0), (![3, -46, -45, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -58, -46, 1], 0), (![0, -45, -45, 1], 0), (![0, -65, -45, 1], 0),
          (![0, -56, -46, 2], 0), (![0, -58, -46, 2], 0), (![5, -65, -45, 1], 0),
          (![13, -61, -45, 1], 0), (![3, -66, -45, 1], 0), (![6, -62, -46, 1], 0),
          (![12, -37, -43, 1], 0), (![33, -39, -39, 1], 0), (![0, -54, -18, 6], 0),
          (![0, -56, -40, 8], 0), (![7, -7, -35, 7], 0), (![3, -63, -45, 3], 0),
          (![20, -61, -44, 1], 0), (![13, -60, -46, 1], 0), (![3, -41, -45, 1], 0),
          (![22, -33, -11, 11], 0), (![8, -36, -44, 4], 0), (![8, -46, -46, 2], 0),
          (![5, -33, -43, 1], 0), (![8, -27, -41, 1], 0), (![2, -68, -46, 1], 0),
          (![8, -67, -46, 1], 0), (![21, -51, -45, 1], 0), (![34, 17, -17, 17], 0),
          (![12, -18, -38, 2], 0), (![24, -36, -42, 2], 0), (![12, -69, -39, 3], 0),
          (![13, -41, -45, 1], 0), (![0, -63, -48, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block011Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![21, 0, -21, 21], 0), (![19, -65, -45, 1], 0), (![20, -45, -45, 1], 0),
          (![0, -62, -48, 2], 0), (![32, -50, -42, 2], 0), (![10, -73, -43, 1], 0),
          (![5, -37, -45, 1], 0), (![7, -65, -48, 1], 0), (![12, -60, -48, 1], 0),
          (![30, -59, -43, 1], 0), (![0, -61, -49, 1], 0), (![4, -70, -46, 2], 0),
          (![4, -68, -44, 4], 0), (![3, -63, -49, 1], 0), (![7, -75, -43, 1], 0),
          (![9, -60, -48, 3], 0), (![0, -66, -49, 1], 0), (![24, -45, -45, 1], 0),
          (![3, -33, -45, 3], 0), (![24, -40, -44, 4], 0), (![8, -38, -46, 2], 0),
          (![6, -53, -49, 1], 0), (![0, -51, -49, 1], 0), (![13, -72, -46, 1], 0),
          (![6, -68, -49, 1], 0), (![3, -69, -49, 1], 0), (![13, -63, -49, 1], 0),
          (![14, -70, -46, 2], 0), (![0, -60, -50, 2], 0), (![1, -49, -49, 1], 0),
          (![0, -71, -49, 1], 0), (![0, -67, -50, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block011_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 11
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block012Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -67, -50, 1], 0), (![24, -63, -45, 3], 0), (![8, -49, -49, 1], 0),
          (![22, 0, -22, 22], 0), (![36, 18, -18, 18], 0), (![21, -25, -41, 1], 0),
          (![1, -73, -49, 1], 0), (![3, -77, -46, 1], 0), (![1, -62, -51, 1], 0),
          (![2, -63, -51, 1], 0), (![2, -59, -51, 1], 0), (![0, -50, -50, 2], 0),
          (![8, -72, -44, 4], 0), (![1, -57, -51, 1], 0), (![7, -59, -51, 1], 0),
          (![8, -60, -51, 1], 0), (![8, -74, -49, 1], 0), (![1, -55, -51, 1], 0),
          (![8, -57, -51, 1], 0), (![24, -36, -12, 12], 0), (![8, -70, -50, 2], 0),
          (![12, -63, -51, 1], 0), (![6, -63, -51, 3], 0), (![13, -62, -51, 1], 0),
          (![3, -72, -51, 1], 0), (![22, -23, -41, 1], 0), (![7, -53, -51, 1], 0),
          (![0, -78, -46, 2], 0), (![2, -64, -52, 2], 0), (![8, -43, -49, 1], 0),
          (![25, -61, -49, 1], 0), (![2, -74, -51, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block012_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 12
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block013Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -50, -51, 1], 0), (![17, -63, -51, 1], 0), (![1, -75, -51, 1], 0),
          (![4, -68, -52, 2], 0), (![8, -74, -50, 2], 0), (![0, -63, -45, 9], 0),
          (![16, -55, -51, 1], 0), (![23, 0, -23, 23], 0), (![6, -48, -51, 3], 0),
          (![2, -67, -53, 1], 0), (![0, -69, -53, 1], 0), (![18, -70, -50, 2], 0),
          (![0, -52, -52, 4], 0), (![0, -59, -53, 1], 0), (![4, -59, -53, 1], 0),
          (![14, -42, -49, 7], 0), (![2, -72, -53, 1], 0), (![38, 19, -19, 19], 0),
          (![0, -73, -53, 1], 0), (![8, -8, -40, 8], 0), (![14, -30, -46, 2], 0),
          (![5, -73, -53, 1], 0), (![22, -25, -43, 1], 0), (![21, -72, -48, 3], 0),
          (![1, -68, -54, 1], 0), (![2, -75, -53, 1], 0), (![21, -63, -51, 3], 0),
          (![12, -42, -50, 2], 0), (![4, -76, -52, 2], 0), (![7, -75, -53, 1], 0),
          (![22, -53, -51, 1], 0), (![8, -69, -54, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block013_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 13
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block014Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -73, -54, 1], 0), (![17, -67, -53, 1], 0), (![0, -63, -21, 7], 0),
          (![10, -40, -50, 2], 0), (![16, -42, -50, 2], 0), (![9, -53, -53, 1], 0),
          (![10, -53, -53, 1], 0), (![13, -68, -54, 1], 0), (![1, -66, -55, 1], 0),
          (![6, -81, -39, 3], 0), (![1, -71, -55, 1], 0), (![8, -26, -46, 2], 0),
          (![24, 0, -24, 24], 0), (![22, -49, -51, 1], 0), (![1, -61, -55, 1], 0),
          (![5, -62, -55, 1], 0), (![0, -60, -55, 1], 0), (![10, -67, -55, 1], 0),
          (![21, -47, -51, 1], 0), (![0, -76, -52, 4], 0), (![32, -62, -50, 2], 0),
          (![11, -71, -55, 1], 0), (![9, -49, -53, 1], 0), (![13, -66, -55, 1], 0),
          (![8, -79, -54, 1], 0), (![26, -39, -13, 13], 0), (![4, -57, -55, 1], 0),
          (![0, -66, -54, 6], 0), (![0, -68, -56, 2], 0), (![13, -61, -55, 1], 0),
          (![12, -21, -45, 3], 0), (![8, -70, -56, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block014_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 14
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block015Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -75, -56, 1], 0), (![22, -75, -53, 1], 0), (![5, -55, -55, 1], 0),
          (![8, -68, -56, 2], 0), (![0, -34, -50, 2], 0), (![15, -75, -55, 1], 0),
          (![1, -81, -55, 1], 0), (![11, -56, -55, 1], 0), (![12, -73, -56, 1], 0),
          (![10, -55, -55, 1], 0), (![2, -71, -57, 1], 0), (![8, -34, -50, 2], 0),
          (![16, -76, -52, 4], 0), (![45, -45, -45, 3], 0), (![7, -71, -57, 1], 0),
          (![3, -80, -56, 1], 0), (![21, -78, -51, 3], 0), (![11, -81, -55, 1], 0),
          (![1, -51, -55, 1], 0), (![4, -72, -56, 4], 0), (![40, -38, -46, 2], 0),
          (![13, -81, -55, 1], 0), (![2, -61, -57, 1], 0), (![3, -82, -56, 1], 0),
          (![12, -66, -57, 1], 0), (![20, -77, -55, 1], 0), (![7, -61, -57, 1], 0),
          (![38, -54, -50, 2], 0), (![32, -70, -52, 2], 0), (![5, -85, -55, 1], 0),
          (![2, -81, -57, 1], 0), (![9, -72, -57, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block015_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 15
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block016Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -82, -56, 1], 0), (![13, -51, -55, 1], 0), (![3, -57, -57, 3], 0),
          (![6, -68, -58, 2], 0), (![6, -66, -58, 2], 0), (![8, -35, -51, 1], 0),
          (![0, -87, -55, 1], 0), (![4, -79, -58, 1], 0), (![2, -80, -58, 1], 0),
          (![5, -87, -55, 1], 0), (![12, -81, -57, 1], 0), (![2, -78, -58, 2], 0),
          (![12, -76, -56, 4], 0), (![0, -71, -59, 1], 0), (![1, -69, -59, 1], 0),
          (![0, -76, -59, 1], 0), (![3, -68, -59, 1], 0), (![42, 21, -21, 21], 0),
          (![8, -73, -59, 1], 0), (![16, -36, -52, 4], 0), (![6, -78, -54, 6], 0),
          (![3, -79, -59, 1], 0), (![17, -81, -57, 1], 0), (![30, -62, -55, 1], 0),
          (![3, -64, -59, 1], 0), (![0, -81, -59, 1], 0), (![1, -63, -59, 1], 0),
          (![10, -90, -50, 2], 0), (![26, 0, -26, 26], 0), (![13, -69, -59, 1], 0),
          (![11, -79, -59, 1], 0), (![0, -75, -60, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block016_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 16
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block017Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -77, -60, 1], 0), (![0, -61, -59, 1], 0), (![4, -61, -59, 1], 0),
          (![0, -36, -54, 6], 0), (![28, -42, -14, 14], 0), (![8, -83, -59, 1], 0),
          (![9, -9, -45, 9], 0), (![4, -80, -60, 1], 0), (![3, -81, -60, 1], 0),
          (![1, -59, -59, 1], 0), (![15, -45, -55, 1], 0), (![2, -86, -58, 2], 0),
          (![0, -68, -60, 4], 0), (![11, -91, -55, 1], 0), (![8, -59, -59, 1], 0),
          (![0, -89, -58, 1], 0), (![6, -58, -59, 1], 0), (![1, -75, -61, 1], 0),
          (![3, -77, -61, 1], 0), (![16, -48, -56, 8], 0), (![18, -82, -58, 2], 0),
          (![3, -87, -57, 3], 0), (![2, -69, -61, 1], 0), (![7, -78, -61, 1], 0),
          (![0, -81, -60, 3], 0), (![21, -79, -59, 1], 0), (![1, -67, -61, 1], 0),
          (![20, -82, -58, 2], 0), (![24, -84, -56, 2], 0), (![6, -89, -59, 1], 0),
          (![16, -59, -59, 1], 0), (![2, -84, -61, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block017_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 17
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block018Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![13, -72, -61, 1], 0), (![3, -65, -61, 1], 0), (![3, -85, -61, 1], 0),
          (![10, -84, -60, 2], 0), (![44, 22, -22, 22], 0), (![6, -85, -61, 1], 0),
          (![16, -75, -61, 1], 0), (![27, 0, -27, 27], 0), (![19, -82, -60, 1], 0),
          (![1, -87, -61, 1], 0), (![6, -93, -51, 3], 0), (![2, -70, -62, 2], 0),
          (![0, -72, -24, 8], 0), (![18, -77, -61, 1], 0), (![8, -87, -61, 1], 0),
          (![16, -82, -61, 1], 0), (![8, -62, -61, 1], 0), (![24, -61, -59, 1], 0),
          (![3, -93, -59, 1], 0), (![4, -84, -60, 4], 0), (![4, -66, -62, 2], 0),
          (![0, -51, -59, 1], 0), (![0, -79, -63, 1], 0), (![3, -90, -61, 1], 0),
          (![5, -78, -63, 1], 0), (![42, -81, -45, 3], 0), (![4, -73, -63, 1], 0),
          (![14, -78, -62, 2], 0), (![18, -66, -60, 6], 0), (![4, -83, -63, 1], 0),
          (![16, -87, -61, 1], 0), (![2, -70, -63, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block018_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 18
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block019Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -74, -63, 1], 0), (![0, -69, -63, 1], 0), (![4, -69, -63, 1], 0),
          (![12, -84, -62, 2], 0), (![14, -66, -62, 2], 0), (![12, -59, -61, 1], 0),
          (![2, -93, -61, 1], 0), (![12, -72, -63, 1], 0), (![0, -88, -63, 1], 0),
          (![8, -57, -61, 1], 0), (![7, -93, -61, 1], 0), (![66, -6, -30, 6], 0),
          (![16, -92, -52, 4], 0), (![18, -93, -59, 1], 0), (![9, -81, -63, 3], 0),
          (![3, -84, -64, 1], 0), (![2, -90, -63, 1], 0), (![17, -59, -61, 1], 0),
          (![7, -65, -63, 1], 0), (![28, 0, -28, 28], 0), (![4, -58, -62, 2], 0),
          (![0, -77, -55, 11], 0), (![0, -63, -63, 1], 0), (![11, -83, -64, 1], 0),
          (![3, -88, -64, 1], 0), (![5, -63, -63, 1], 0), (![46, 23, -23, 23], 0),
          (![12, -90, -62, 2], 0), (![28, -84, -60, 2], 0), (![6, -87, -63, 3], 0),
          (![22, -77, -63, 1], 0), (![1, -76, -65, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block019_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 19
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block020Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -60, -63, 3], 0), (![0, -85, -65, 1], 0), (![4, -85, -65, 1], 0),
          (![14, -82, -64, 2], 0), (![2, -94, -62, 2], 0), (![0, -87, -65, 1], 0),
          (![0, -77, -63, 7], 0), (![19, -88, -63, 1], 0), (![5, -72, -65, 1], 0),
          (![1, -71, -65, 1], 0), (![19, -89, -63, 1], 0), (![2, -54, -62, 2], 0),
          (![12, -80, -64, 4], 0), (![4, -59, -63, 1], 0), (![8, -71, -65, 1], 0),
          (![9, -90, -63, 3], 0), (![1, -82, -66, 1], 0), (![1, -91, -65, 1], 0),
          (![6, -57, -63, 3], 0), (![4, -44, -60, 4], 0), (![0, -78, -66, 2], 0),
          (![2, -97, -63, 1], 0), (![0, -67, -65, 1], 0), (![3, -87, -66, 1], 0),
          (![2, -88, -66, 1], 0), (![5, -67, -65, 1], 0), (![18, -99, -59, 1], 0),
          (![0, -86, -66, 2], 0), (![8, -76, -66, 2], 0), (![49, -57, -55, 1], 0),
          (![16, -71, -65, 1], 0), (![7, -89, -66, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block020_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 20
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block021Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![29, 0, -29, 29], 0), (![21, -87, -63, 3], 0), (![20, -85, -65, 1], 0),
          (![14, -92, -64, 2], 0), (![48, -54, -54, 6], 0), (![2, -81, -67, 1], 0),
          (![9, -65, -65, 1], 0), (![2, -86, -67, 1], 0), (![16, -85, -66, 1], 0),
          (![7, -81, -67, 1], 0), (![10, -95, -65, 1], 0), (![14, -74, -66, 2], 0),
          (![32, -84, -60, 4], 0), (![17, -97, -63, 1], 0), (![5, -97, -65, 1], 0),
          (![7, -76, -67, 1], 0), (![3, -95, -66, 1], 0), (![2, -91, -67, 1], 0),
          (![14, -95, -65, 1], 0), (![48, 24, -24, 24], 0), (![14, -70, -66, 2], 0),
          (![7, -91, -67, 1], 0), (![3, -51, -63, 3], 0), (![12, -76, -67, 1], 0),
          (![0, -84, -68, 1], 0), (![2, -71, -67, 1], 0), (![8, -61, -65, 1], 0),
          (![10, -66, -66, 2], 0), (![0, -82, -68, 2], 0), (![7, -71, -67, 1], 0),
          (![1, -45, -61, 1], 0), (![4, -89, -68, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block021_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 21
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block022Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![22, -88, -66, 1], 0), (![20, -65, -65, 1], 0), (![5, -103, -63, 1], 0),
          (![2, -88, -68, 2], 0), (![26, -54, -62, 2], 0), (![6, -99, -63, 3], 0),
          (![24, -67, -65, 1], 0), (![0, -93, -68, 1], 0), (![18, -54, -63, 9], 0),
          (![17, -91, -67, 1], 0), (![8, -101, -65, 1], 0), (![0, -98, -66, 2], 0),
          (![32, -48, -16, 16], 0), (![22, -81, -67, 1], 0), (![3, -83, -69, 1], 0),
          (![1, -88, -69, 1], 0), (![6, -84, -69, 1], 0), (![3, -89, -69, 1], 0),
          (![1, -79, -69, 1], 0), (![8, -84, -68, 4], 0), (![10, -98, -66, 2], 0),
          (![7, -91, -63, 7], 0), (![9, -81, -69, 1], 0), (![0, -84, -69, 3], 0),
          (![13, -100, -66, 1], 0), (![3, -93, -69, 1], 0), (![0, -87, -69, 3], 0),
          (![14, -46, -62, 2], 0), (![2, -96, -68, 2], 0), (![11, -79, -69, 1], 0),
          (![13, -89, -69, 1], 0), (![11, -78, -69, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block022_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 22
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block023Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -74, -69, 1], 0), (![13, -79, -69, 1], 0), (![11, -93, -69, 1], 0),
          (![14, -60, -66, 2], 0), (![8, -58, -66, 2], 0), (![5, -105, -65, 1], 0),
          (![6, -73, -69, 1], 0), (![3, -91, -70, 1], 0), (![0, -42, -63, 7], 0),
          (![0, -81, -27, 9], 0), (![33, -91, -65, 1], 0), (![0, -90, -70, 2], 0),
          (![0, -84, -60, 12], 0), (![4, -71, -69, 1], 0), (![3, -99, -69, 1], 0),
          (![0, -95, -70, 1], 0), (![4, -95, -70, 1], 0), (![6, -99, -69, 1], 0),
          (![9, -71, -69, 1], 0), (![8, -64, -68, 4], 0), (![0, -94, -70, 2], 0),
          (![1, -69, -69, 1], 0), (![30, -97, -65, 1], 0), (![4, -97, -70, 1], 0),
          (![1, -90, -71, 1], 0), (![3, -85, -71, 1], 0), (![2, -83, -71, 1], 0),
          (![12, -54, -66, 6], 0), (![12, -92, -70, 2], 0), (![2, -93, -71, 1], 0),
          (![12, -69, -69, 3], 0), (![2, -94, -71, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block023_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 23
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block024Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![31, 0, -31, 31], 0), (![1, -95, -71, 1], 0), (![2, -79, -71, 1], 0),
          (![6, -72, -70, 2], 0), (![0, -106, -66, 2], 0), (![17, -61, -67, 1], 0),
          (![1, -97, -71, 1], 0), (![13, -90, -71, 1], 0), (![9, -100, -70, 1], 0),
          (![3, -77, -71, 1], 0), (![15, -101, -69, 1], 0), (![8, -106, -66, 2], 0),
          (![28, -96, -64, 4], 0), (![18, -27, -57, 3], 0), (![12, -79, -71, 1], 0),
          (![12, -105, -68, 1], 0), (![36, -54, -63, 3], 0), (![11, -97, -71, 1], 0),
          (![6, -75, -71, 1], 0), (![28, -84, -68, 4], 0), (![18, -74, -70, 2], 0),
          (![8, -75, -71, 1], 0), (![13, -77, -71, 1], 0), (![8, -100, -71, 1], 0),
          (![25, -90, -70, 1], 0), (![1, -63, -69, 1], 0), (![17, -79, -71, 1], 0),
          (![6, -102, -70, 2], 0), (![6, -94, -72, 2], 0), (![21, -85, -71, 1], 0),
          (![8, -63, -69, 1], 0), (![0, -93, -72, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block024_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 24
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block025Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![21, -82, -71, 1], 0), (![23, -69, -69, 1], 0), (![48, -75, -63, 3], 0),
          (![14, -88, -72, 2], 0), (![12, -102, -70, 2], 0), (![5, -89, -73, 1], 0),
          (![2, -85, -73, 1], 0), (![4, -94, -73, 1], 0), (![7, -104, -71, 1], 0),
          (![34, -51, -17, 17], 0), (![7, -85, -73, 1], 0), (![52, 26, -26, 26], 0),
          (![8, -108, -52, 4], 0), (![10, -93, -73, 1], 0), (![6, -109, -69, 1], 0),
          (![4, -98, -73, 1], 0), (![7, -82, -73, 1], 0), (![6, -105, -69, 3], 0),
          (![5, -99, -73, 1], 0), (![32, 0, -32, 32], 0), (![6, -102, -66, 6], 0),
          (![0, -79, -73, 1], 0), (![11, -11, -55, 11], 0), (![21, -77, -70, 7], 0),
          (![0, -91, -74, 1], 0), (![10, -99, -73, 1], 0), (![14, -83, -73, 1], 0),
          (![6, -62, -70, 2], 0), (![22, -90, -72, 2], 0), (![2, -77, -73, 1], 0),
          (![0, -103, -73, 1], 0), (![5, -96, -74, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block025_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 25
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block026Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -98, -74, 1], 0), (![5, -103, -73, 1], 0), (![19, -93, -73, 1], 0),
          (![36, -60, -66, 6], 0), (![12, -62, -70, 2], 0), (![17, -69, -71, 1], 0),
          (![12, -57, -69, 3], 0), (![12, -102, -73, 1], 0), (![0, -101, -74, 1], 0),
          (![12, -77, -73, 1], 0), (![77, -7, -35, 7], 0), (![28, -70, -70, 2], 0),
          (![0, -88, -72, 8], 0), (![1, -113, -69, 1], 0), (![19, -99, -73, 1], 0),
          (![0, -92, -75, 1], 0), (![4, -92, -75, 1], 0), (![4, -73, -73, 1], 0),
          (![0, -97, -75, 1], 0), (![16, -28, -60, 4], 0), (![8, -110, -70, 2], 0),
          (![21, -105, -69, 3], 0), (![7, -107, -73, 1], 0), (![8, -96, -75, 1], 0),
          (![0, -90, -75, 3], 0), (![4, -85, -75, 1], 0), (![9, -87, -75, 1], 0),
          (![24, -110, -66, 2], 0), (![14, -106, -72, 2], 0), (![19, -103, -73, 1], 0),
          (![6, -101, -75, 1], 0), (![5, -106, -74, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block026_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 26
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block027Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -102, -75, 1], 0), (![8, -101, -75, 1], 0), (![15, -73, -73, 1], 0),
          (![6, -112, -70, 2], 0), (![38, -90, -70, 2], 0), (![16, -91, -75, 1], 0),
          (![6, -81, -75, 1], 0), (![33, 0, -33, 33], 0), (![3, -97, -76, 1], 0),
          (![0, -105, -75, 1], 0), (![54, 27, -27, 27], 0), (![18, -110, -70, 2], 0),
          (![60, -60, -60, 4], 0), (![30, -89, -73, 1], 0), (![0, -91, -65, 13], 0),
          (![7, -99, -76, 1], 0), (![11, -95, -76, 1], 0), (![16, -101, -75, 1], 0),
          (![25, -103, -73, 1], 0), (![28, -104, -68, 4], 0), (![18, -114, -50, 2], 0),
          (![20, -87, -75, 1], 0), (![5, -77, -75, 1], 0), (![8, -102, -76, 1], 0),
          (![7, -103, -76, 1], 0), (![0, -75, -75, 3], 0), (![10, -107, -75, 1], 0),
          (![0, -54, -70, 2], 0), (![12, -108, -66, 6], 0), (![10, -77, -75, 1], 0),
          (![0, -75, -75, 1], 0), (![8, -76, -75, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block027_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 27
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block028Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -105, -76, 1], 0), (![5, -75, -75, 1], 0), (![14, -107, -75, 1], 0),
          (![4, -104, -76, 2], 0), (![10, -54, -70, 2], 0), (![14, -77, -75, 1], 0),
          (![25, -97, -75, 1], 0), (![16, -102, -76, 1], 0), (![8, -107, -76, 1], 0),
          (![2, -115, -73, 1], 0), (![6, -111, -75, 1], 0), (![36, -54, -18, 18], 0),
          (![12, -96, -76, 4], 0), (![8, -111, -75, 1], 0), (![12, -105, -75, 3], 0),
          (![4, -112, -75, 1], 0), (![7, -109, -76, 1], 0), (![12, -65, -73, 1], 0),
          (![19, -77, -75, 1], 0), (![4, -76, -76, 4], 0), (![20, -114, -70, 2], 0),
          (![0, -63, -73, 1], 0), (![4, -63, -73, 1], 0), (![2, -100, -78, 1], 0),
          (![7, -97, -78, 1], 0), (![56, -63, -63, 7], 0), (![6, -71, -75, 1], 0),
          (![2, -98, -78, 2], 0), (![34, 0, -34, 34], 0), (![0, -117, -69, 3], 0),
          (![31, -91, -75, 1], 0), (![5, -116, -74, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block028_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 28
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block029Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -96, -78, 3], 0), (![17, -115, -73, 1], 0), (![18, -111, -75, 1], 0),
          (![6, -88, -78, 2], 0), (![2, -86, -78, 2], 0), (![12, -119, -71, 1], 0),
          (![32, -107, -73, 1], 0), (![10, -104, -78, 1], 0), (![15, -99, -78, 1], 0),
          (![9, -115, -75, 1], 0), (![10, -115, -75, 1], 0), (![10, -102, -78, 2], 0),
          (![56, 28, -28, 28], 0), (![3, -99, -79, 1], 0), (![1, -93, -79, 1], 0),
          (![6, -102, -78, 3], 0), (![6, -94, -79, 1], 0), (![1, -103, -79, 1], 0),
          (![12, -111, -75, 3], 0), (![8, -104, -72, 8], 0), (![28, -114, -70, 2], 0),
          (![9, -101, -79, 1], 0), (![1, -89, -79, 1], 0), (![20, -99, -78, 1], 0),
          (![8, -104, -79, 1], 0), (![9, -91, -79, 1], 0), (![10, -91, -79, 1], 0),
          (![10, -82, -78, 2], 0), (![20, -92, -78, 2], 0), (![13, -93, -79, 1], 0),
          (![14, -101, -79, 1], 0), (![3, -108, -79, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block029_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 29
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block030Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -106, -79, 1], 0), (![27, -105, -75, 3], 0), (![3, -109, -79, 1], 0),
          (![12, -108, -78, 2], 0), (![0, -78, -78, 6], 0), (![6, -109, -79, 1], 0),
          (![16, -103, -79, 1], 0), (![4, -102, -80, 1], 0), (![3, -84, -79, 1], 0),
          (![30, -75, -75, 1], 0), (![14, -59, -73, 1], 0), (![6, -122, -70, 2], 0),
          (![0, -48, -72, 8], 0), (![3, -83, -79, 1], 0), (![10, -65, -75, 1], 0),
          (![0, -107, -80, 1], 0), (![4, -107, -80, 1], 0), (![9, -111, -79, 1], 0),
          (![10, -111, -79, 1], 0), (![12, -12, -60, 12], 0), (![20, -82, -78, 2], 0),
          (![4, -123, -73, 1], 0), (![21, -45, -69, 3], 0), (![11, -106, -80, 1], 0),
          (![0, -110, -80, 1], 0), (![8, -113, -79, 1], 0), (![13, -83, -79, 1], 0),
          (![16, -78, -78, 2], 0), (![12, -76, -78, 2], 0), (![1, -97, -81, 1], 0),
          (![10, -81, -79, 1], 0), (![2, -104, -81, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block030_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 30
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block031Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -98, -81, 1], 0), (![3, -105, -81, 1], 0), (![6, -95, -81, 1], 0),
          (![0, -110, -80, 2], 0), (![28, -102, -78, 2], 0), (![18, -63, -75, 3], 0),
          (![8, -79, -79, 1], 0), (![2, -108, -81, 1], 0), (![6, -114, -78, 3], 0),
          (![15, -81, -79, 1], 0), (![11, -105, -81, 1], 0), (![38, -114, -70, 2], 0),
          (![4, -116, -76, 4], 0), (![28, -99, -79, 1], 0), (![2, -89, -81, 1], 0),
          (![0, -115, -80, 1], 0), (![8, -90, -81, 1], 0), (![58, 29, -29, 29], 0),
          (![38, -57, -19, 19], 0), (![0, -108, -80, 4], 0), (![6, -118, -78, 2], 0),
          (![16, -95, -81, 1], 0), (![3, -87, -81, 1], 0), (![15, -60, -75, 3], 0),
          (![2, -106, -82, 1], 0), (![6, -87, -81, 1], 0), (![24, -63, -75, 3], 0),
          (![0, -98, -70, 14], 0), (![2, -104, -82, 2], 0), (![8, -119, -79, 1], 0),
          (![1, -85, -81, 1], 0), (![17, -108, -81, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block031_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 31
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block032Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -101, -82, 1], 0), (![1, -115, -81, 1], 0), (![28, -109, -79, 1], 0),
          (![16, -112, -80, 2], 0), (![32, -106, -78, 2], 0), (![21, -105, -81, 1], 0),
          (![8, -115, -81, 1], 0), (![22, -104, -81, 1], 0), (![7, -111, -82, 1], 0),
          (![12, -39, -69, 3], 0), (![3, -73, -79, 1], 0), (![2, -110, -82, 2], 0),
          (![36, 0, -36, 36], 0), (![0, -103, -83, 1], 0), (![14, -63, -77, 7], 0),
          (![4, -104, -83, 1], 0), (![12, -111, -82, 1], 0), (![2, -107, -83, 1], 0),
          (![7, -105, -83, 1], 0), (![8, -124, -68, 4], 0), (![12, -90, -82, 2], 0),
          (![7, -107, -83, 1], 0), (![5, -109, -83, 1], 0), (![2, -110, -83, 1], 0),
          (![10, -98, -83, 1], 0), (![6, -123, -79, 1], 0), (![0, -93, -83, 1], 0),
          (![0, -114, -78, 6], 0), (![0, -120, -80, 2], 0), (![5, -93, -83, 1], 0),
          (![48, -93, -75, 3], 0), (![9, -94, -83, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block032_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 32
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block033Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -112, -83, 1], 0), (![4, -113, -83, 1], 0), (![10, -71, -79, 1], 0),
          (![6, -84, -82, 2], 0), (![62, -82, -70, 2], 0), (![14, -109, -83, 1], 0),
          (![9, -113, -83, 1], 0), (![0, -106, -84, 1], 0), (![22, -66, -77, 11], 0),
          (![0, -89, -83, 1], 0), (![4, -89, -83, 1], 0), (![24, -98, -82, 2], 0),
          (![56, -108, -60, 4], 0), (![0, -99, -81, 9], 0), (![20, -103, -83, 1], 0),
          (![0, -111, -84, 1], 0), (![0, -102, -84, 3], 0), (![22, -83, -81, 1], 0),
          (![2, -87, -83, 1], 0), (![24, -88, -80, 8], 0), (![22, -110, -82, 2], 0),
          (![34, -81, -79, 1], 0), (![7, -87, -83, 1], 0), (![5, -118, -83, 1], 0),
          (![3, -114, -84, 1], 0), (![19, -93, -83, 1], 0), (![21, -123, -79, 1], 0),
          (![6, -126, -78, 2], 0), (![4, -112, -84, 2], 0), (![2, -85, -83, 1], 0),
          (![12, -87, -83, 1], 0), (![12, -102, -84, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block033_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 33
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block034Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -102, -85, 1], 0), (![4, -105, -85, 1], 0), (![0, -51, -75, 3], 0),
          (![12, -80, -82, 2], 0), (![4, -78, -82, 2], 0), (![6, -101, -85, 1], 0),
          (![3, -111, -85, 1], 0), (![37, 0, -37, 37], 0), (![3, -118, -84, 1], 0),
          (![0, -97, -85, 1], 0), (![4, -97, -85, 1], 0), (![10, -62, -78, 2], 0),
          (![88, -8, -40, 8], 0), (![15, -119, -83, 1], 0), (![0, -95, -85, 1], 0),
          (![6, -96, -85, 1], 0), (![10, -112, -85, 1], 0), (![12, -51, -75, 3], 0),
          (![5, -115, -85, 1], 0), (![12, -108, -84, 4], 0), (![24, -114, -78, 6], 0),
          (![17, -85, -83, 1], 0), (![38, -105, -81, 1], 0), (![6, -116, -85, 1], 0),
          (![14, -112, -85, 1], 0), (![0, -99, -33, 11], 0), (![10, -123, -83, 1], 0),
          (![34, -98, -82, 2], 0), (![24, -102, -84, 2], 0), (![7, -119, -77, 7], 0),
          (![3, -91, -85, 1], 0), (![1, -112, -86, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block034_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 34
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block035Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -92, -85, 1], 0), (![6, -91, -85, 1], 0), (![14, -123, -83, 1], 0),
          (![6, -108, -84, 6], 0), (![0, -98, -86, 2], 0), (![4, -79, -83, 1], 0),
          (![60, -57, -69, 3], 0), (![3, -115, -86, 1], 0), (![8, -123, -84, 1], 0),
          (![7, -129, -81, 1], 0), (![3, -121, -85, 1], 0), (![8, -98, -86, 2], 0),
          (![8, -116, -84, 4], 0), (![6, -121, -85, 1], 0), (![19, -115, -85, 1], 0),
          (![16, -107, -86, 1], 0), (![42, -70, -77, 7], 0), (![12, -129, -81, 1], 0),
          (![14, -131, -79, 1], 0), (![4, -80, -84, 4], 0), (![14, -110, -86, 2], 0),
          (![57, -81, -75, 3], 0), (![15, -79, -83, 1], 0), (![11, -117, -86, 1], 0),
          (![48, -105, -78, 3], 0), (![9, -87, -85, 1], 0), (![10, -87, -85, 1], 0),
          (![0, -118, -86, 2], 0), (![10, -116, -86, 2], 0), (![13, -13, -65, 13], 0),
          (![24, -95, -85, 1], 0), (![16, -124, -84, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block035_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 35
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block036Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -119, -86, 1], 0), (![62, 31, -31, 31], 0), (![4, -125, -85, 1], 0),
          (![38, 0, -38, 38], 0), (![10, -118, -86, 2], 0), (![9, -85, -85, 1], 0),
          (![10, -85, -85, 1], 0), (![9, -102, -87, 3], 0), (![17, -118, -86, 1], 0),
          (![40, -121, -79, 1], 0), (![9, -99, -87, 3], 0), (![22, -74, -82, 2], 0),
          (![12, -120, -84, 4], 0), (![2, -133, -81, 1], 0), (![0, -127, -85, 1], 0),
          (![4, -109, -88, 1], 0), (![0, -113, -88, 1], 0), (![5, -127, -85, 1], 0),
          (![15, -129, -83, 1], 0), (![8, -76, -84, 4], 0), (![0, -86, -86, 2], 0),
          (![31, -111, -85, 1], 0), (![3, -59, -79, 1], 0), (![26, -112, -86, 1], 0),
          (![7, -115, -88, 1], 0), (![3, -117, -87, 3], 0), (![3, -81, -85, 1], 0),
          (![8, -86, -86, 2], 0), (![18, -114, -84, 6], 0), (![6, -81, -85, 1], 0),
          (![28, -91, -85, 1], 0), (![0, -119, -88, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block036_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 36
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block037Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -119, -88, 1], 0), (![20, -129, -83, 1], 0), (![20, -125, -85, 1], 0),
          (![6, -116, -88, 2], 0), (![16, -130, -82, 2], 0), (![35, -107, -85, 1], 0),
          (![5, -133, -83, 1], 0), (![7, -120, -88, 1], 0), (![1, -108, -89, 1], 0),
          (![3, -109, -89, 1], 0), (![3, -113, -89, 1], 0), (![24, -54, -78, 6], 0),
          (![28, -116, -84, 4], 0), (![6, -113, -89, 1], 0), (![9, -117, -81, 9], 0),
          (![0, -123, -88, 1], 0), (![5, -116, -89, 1], 0), (![10, -111, -89, 1], 0),
          (![6, -103, -89, 1], 0), (![64, -72, -72, 8], 0), (![66, -34, -62, 2], 0),
          (![8, -103, -89, 1], 0), (![3, -119, -89, 1], 0), (![10, -116, -89, 1], 0),
          (![8, -118, -89, 1], 0), (![6, -119, -89, 1], 0), (![1, -99, -89, 1], 0),
          (![6, -134, -82, 2], 0), (![8, -122, -88, 2], 0), (![15, -135, -75, 3], 0),
          (![5, -121, -89, 1], 0), (![14, -126, -77, 7], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block037_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 37
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block038Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![39, 0, -39, 39], 0), (![33, -63, -79, 1], 0), (![25, -127, -85, 1], 0),
          (![34, -100, -86, 2], 0), (![18, -126, -86, 2], 0), (![3, -123, -89, 1], 0),
          (![19, -111, -89, 1], 0), (![1, -116, -90, 1], 0), (![0, -117, -90, 1], 0),
          (![13, -99, -89, 1], 0), (![18, -103, -89, 1], 0), (![0, -114, -90, 2], 0),
          (![64, 32, -32, 32], 0), (![14, -121, -89, 1], 0), (![11, -123, -89, 1], 0),
          (![0, -54, -81, 9], 0), (![3, -94, -89, 1], 0), (![18, -119, -89, 1], 0),
          (![42, -63, -21, 21], 0), (![4, -68, -84, 4], 0), (![6, -102, -90, 2], 0),
          (![1, -93, -89, 1], 0), (![35, -87, -85, 1], 0), (![9, -120, -90, 1], 0),
          (![5, -122, -90, 1], 0), (![9, -135, -85, 1], 0), (![8, -93, -89, 1], 0),
          (![32, -70, -82, 2], 0), (![8, -100, -90, 2], 0), (![34, -85, -85, 1], 0),
          (![2, -113, -91, 1], 0), (![1, -110, -91, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block038_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 38
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block039Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![14, -120, -90, 1], 0), (![3, -129, -87, 3], 0), (![1, -107, -91, 1], 0),
          (![10, -120, -90, 2], 0), (![0, -102, -90, 6], 0), (![6, -117, -91, 1], 0),
          (![1, -105, -91, 1], 0), (![1, -126, -90, 1], 0), (![3, -120, -91, 1], 0),
          (![8, -129, -89, 1], 0), (![12, -113, -91, 1], 0), (![20, -110, -90, 2], 0),
          (![8, -132, -84, 4], 0), (![11, -107, -91, 1], 0), (![10, -137, -85, 1], 0),
          (![1, -102, -91, 1], 0), (![6, -122, -91, 1], 0), (![2, -123, -91, 1], 0),
          (![5, -131, -89, 1], 0), (![24, -72, -84, 12], 0), (![8, -94, -90, 2], 0),
          (![7, -123, -91, 1], 0), (![27, -123, -87, 3], 0), (![3, -100, -91, 1], 0),
          (![7, -124, -91, 1], 0), (![3, -125, -91, 1], 0), (![2, -99, -91, 1], 0),
          (![22, -102, -90, 2], 0), (![6, -92, -90, 2], 0), (![12, -123, -91, 1], 0),
          (![7, -99, -91, 1], 0), (![7, -116, -92, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block039_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 39
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block040Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -100, -91, 1], 0), (![1, -127, -91, 1], 0), (![11, -125, -91, 1], 0),
          (![4, -116, -92, 2], 0), (![0, -90, -90, 2], 0), (![30, -123, -87, 3], 0),
          (![6, -97, -91, 1], 0), (![7, -121, -92, 1], 0), (![36, -126, -84, 3], 0),
          (![8, -97, -91, 1], 0), (![46, -91, -85, 1], 0), (![0, -130, -90, 2], 0),
          (![0, -112, -92, 4], 0), (![13, -133, -89, 1], 0), (![3, -95, -91, 1], 0),
          (![12, -121, -92, 1], 0), (![1, -130, -91, 1], 0), (![6, -95, -91, 1], 0),
          (![17, -99, -91, 1], 0), (![0, -116, -92, 4], 0), (![10, -130, -90, 2], 0),
          (![6, -141, -85, 1], 0), (![2, -117, -93, 1], 0), (![15, -126, -90, 3], 0),
          (![4, -118, -93, 1], 0), (![16, -97, -91, 1], 0), (![66, 33, -33, 33], 0),
          (![26, -122, -90, 2], 0), (![6, -132, -90, 2], 0), (![5, -109, -93, 1], 0),
          (![10, -113, -93, 1], 0), (![5, -108, -93, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block040_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 40
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block041Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -92, -91, 1], 0), (![0, -91, -91, 7], 0), (![5, -123, -93, 1], 0),
          (![12, -124, -92, 2], 0), (![24, -74, -86, 2], 0), (![2, -105, -93, 1], 0),
          (![2, -125, -93, 1], 0), (![11, -132, -91, 1], 0), (![15, -114, -93, 1], 0),
          (![3, -105, -93, 3], 0), (![7, -125, -93, 1], 0), (![66, -78, -78, 2], 0),
          (![0, -108, -36, 12], 0), (![4, -103, -93, 1], 0), (![17, -117, -93, 1], 0),
          (![9, -104, -93, 1], 0), (![10, -104, -93, 1], 0), (![12, -105, -93, 1], 0),
          (![9, -103, -93, 1], 0), (![0, -112, -80, 16], 0), (![14, -14, -70, 14], 0),
          (![2, -89, -91, 1], 0), (![19, -119, -93, 1], 0), (![4, -121, -94, 1], 0),
          (![8, -119, -94, 1], 0), (![19, -109, -93, 1], 0), (![30, -131, -89, 1], 0),
          (![6, -126, -90, 6], 0), (![40, -122, -88, 2], 0), (![0, -99, -93, 1], 0),
          (![6, -99, -93, 3], 0), (![6, -124, -94, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block041_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 41
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block042Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![41, 0, -41, 41], 0), (![3, -137, -91, 1], 0), (![6, -79, -89, 1], 0),
          (![26, -120, -92, 2], 0), (![6, -82, -90, 2], 0), (![3, -87, -91, 1], 0),
          (![14, -129, -93, 1], 0), (![12, -130, -93, 1], 0), (![1, -128, -94, 1], 0),
          (![15, -129, -93, 1], 0), (![0, -133, -93, 1], 0), (![44, -66, -22, 22], 0),
          (![16, -72, -88, 8], 0), (![21, -117, -93, 3], 0), (![0, -115, -95, 1], 0),
          (![0, -120, -95, 1], 0), (![27, -99, -90, 9], 0), (![3, -121, -95, 1], 0),
          (![27, -117, -93, 1], 0), (![16, -92, -92, 4], 0), (![10, -66, -86, 2], 0),
          (![3, -111, -95, 1], 0), (![10, -117, -95, 1], 0), (![4, -131, -94, 1], 0),
          (![5, -110, -95, 1], 0), (![4, -125, -95, 1], 0), (![11, -121, -95, 1], 0),
          (![16, -54, -82, 2], 0), (![4, -136, -92, 2], 0), (![0, -127, -95, 1], 0),
          (![0, -107, -95, 1], 0), (![18, -126, -93, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block042_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 42
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block043Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -133, -94, 1], 0), (![5, -107, -95, 1], 0), (![21, -99, -93, 3], 0),
          (![16, -134, -92, 2], 0), (![42, -102, -90, 2], 0), (![2, -137, -93, 1], 0),
          (![46, -137, -81, 1], 0), (![14, -110, -95, 1], 0), (![13, -126, -95, 1], 0),
          (![7, -137, -93, 1], 0), (![15, -125, -95, 1], 0), (![68, 34, -34, 34], 0),
          (![24, -36, -76, 4], 0), (![3, -131, -95, 1], 0), (![10, -105, -95, 1], 0),
          (![7, -119, -96, 1], 0), (![8, -120, -96, 1], 0), (![99, -9, -45, 9], 0),
          (![3, -61, -85, 1], 0), (![48, -72, -84, 4], 0), (![24, -138, -78, 6], 0),
          (![21, -121, -95, 1], 0), (![11, -131, -95, 1], 0), (![3, -127, -96, 1], 0),
          (![14, -130, -95, 1], 0), (![3, -101, -95, 1], 0), (![13, -131, -95, 1], 0),
          (![26, -82, -90, 2], 0), (![0, -126, -96, 2], 0), (![19, -107, -95, 1], 0),
          (![20, -127, -95, 1], 0), (![4, -100, -95, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block043_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 43
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block044Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -130, -96, 1], 0), (![4, -89, -93, 1], 0), (![5, -135, -95, 1], 0),
          (![42, 0, -42, 42], 0), (![38, -130, -90, 2], 0), (![35, -123, -93, 1], 0),
          (![6, -87, -93, 3], 0), (![16, -125, -96, 1], 0), (![3, -132, -96, 1], 0),
          (![10, -135, -95, 1], 0), (![34, -103, -93, 1], 0), (![40, -90, -90, 2], 0),
          (![0, -124, -96, 4], 0), (![24, -127, -95, 1], 0), (![5, -137, -95, 1], 0),
          (![19, -132, -95, 1], 0), (![7, -133, -96, 1], 0), (![4, -97, -95, 1], 0),
          (![25, -107, -95, 1], 0), (![64, -100, -84, 4], 0), (![20, -146, -86, 2], 0),
          (![18, -135, -93, 3], 0), (![0, -133, -91, 7], 0), (![3, -135, -96, 1], 0),
          (![42, -126, -90, 3], 0), (![30, -115, -95, 1], 0), (![35, -129, -93, 1], 0),
          (![10, -74, -90, 2], 0), (![14, -130, -96, 2], 0), (![0, -95, -95, 1], 0),
          (![4, -95, -95, 1], 0), (![20, -100, -95, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block044_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 44
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block045Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -135, -96, 1], 0), (![20, -89, -93, 1], 0), (![15, -97, -95, 1], 0),
          (![24, -120, -96, 2], 0), (![60, -118, -86, 2], 0), (![1, -77, -91, 1], 0),
          (![29, -93, -93, 1], 0), (![21, -123, -96, 3], 0), (![5, -124, -98, 1], 0),
          (![3, -141, -95, 1], 0), (![3, -141, -93, 3], 0), (![0, -122, -98, 2], 0),
          (![8, -140, -92, 4], 0), (![28, -131, -95, 1], 0), (![40, -103, -93, 1], 0),
          (![0, -129, -98, 1], 0), (![4, -129, -98, 1], 0), (![20, -97, -95, 1], 0),
          (![11, -141, -95, 1], 0), (![8, -136, -88, 8], 0), (![6, -126, -98, 2], 0),
          (![42, -105, -93, 1], 0), (![13, -141, -95, 1], 0), (![12, -127, -98, 1], 0),
          (![2, -132, -98, 1], 0), (![3, -81, -93, 3], 0), (![36, -121, -95, 1], 0),
          (![14, -150, -86, 2], 0), (![18, -120, -96, 6], 0), (![3, -91, -95, 1], 0),
          (![20, -95, -95, 1], 0), (![11, -140, -96, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block045_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 45
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block046Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![28, -130, -96, 1], 0), (![37, -139, -91, 1], 0), (![0, -121, -99, 1], 0),
          (![0, -132, -98, 2], 0), (![48, -90, -90, 2], 0), (![3, -119, -99, 1], 0),
          (![11, -91, -95, 1], 0), (![43, 0, -43, 43], 0), (![0, -116, -99, 1], 0),
          (![46, -69, -23, 23], 0), (![3, -129, -99, 1], 0), (![6, -66, -90, 6], 0),
          (![48, -80, -88, 8], 0), (![6, -129, -99, 1], 0), (![0, -117, -99, 3], 0),
          (![26, -78, -91, 13], 0), (![6, -114, -99, 1], 0), (![3, -113, -99, 1], 0),
          (![13, -119, -99, 1], 0), (![16, -76, -92, 4], 0), (![12, -106, -98, 2], 0),
          (![1, -133, -99, 1], 0), (![0, -111, -99, 1], 0), (![7, -144, -96, 1], 0),
          (![1, -134, -99, 1], 0), (![5, -111, -99, 1], 0), (![8, -133, -99, 1], 0),
          (![0, -102, -98, 2], 0), (![26, -144, -92, 2], 0), (![0, -129, -99, 3], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block046_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code 46
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Witnesses :
    Fin 47 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block010Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block011Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block012Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block013Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block014Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block015Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block016Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block017Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block018Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block019Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block020Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block021Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block022Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block023Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block024Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block025Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block026Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block027Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block028Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block029Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block030Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block031Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block032Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block033Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block034Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block035Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block036Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block037Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block038Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block039Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block040Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block041Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block042Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block043Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block044Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block045Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block046Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative087_checked :
    ∀ b : Fin 47,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block010_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block011_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block012_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block013_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block014_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block015_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block016_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block017_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block018_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block019_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block020_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block021_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block022_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block023_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block024_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block025_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block026_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block027_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block028_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block029_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block030_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block031_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block032_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block033_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block034_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block035_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block036_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block037_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block038_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block039_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block040_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block041_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block042_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block043_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block044_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block045_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Block046_checked

/-- The checked finite certificate for representative 087. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative087 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative087_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative087Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative087_checked

/-- Escalation code for representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 2, 22)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -1, -1, 1], 0), (![1, 2, -1, 1], 0), (![0, 4, -1, 1], 0), (![0, -2, -2, 2], 0),
          (![2, 4, -2, 2], 0), (![0, -2, -5, 1], 0), (![4, -2, -5, 1], 0),
          (![0, -3, -3, 3], 0), (![2, -5, -7, 1], 0), (![0, -4, -7, 1], 0),
          (![3, 6, -3, 3], 0), (![0, 8, -2, 2], 0), (![0, -4, -4, 4], 0),
          (![1, -12, -9, 1], 0), (![0, -14, -7, 1], 0), (![0, -12, -10, 1], 0),
          (![4, -12, -10, 1], 0), (![7, -8, -9, 1], 0), (![1, -14, -11, 1], 0),
          (![4, 8, -4, 4], 0), (![0, -4, -10, 2], 0), (![1, -8, -11, 1], 0),
          (![5, -16, -11, 1], 0), (![4, -14, -12, 1], 0), (![0, -18, -12, 1], 0),
          (![0, 12, -3, 3], 0), (![5, -6, -11, 1], 0), (![8, -4, -10, 2], 0),
          (![0, -6, -6, 6], 0), (![1, -4, -11, 1], 0), (![6, 0, -9, 1], 0),
          (![2, -19, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -20, -14, 1], 0), (![10, -6, -11, 1], 0), (![0, -20, -15, 1], 0),
          (![4, -10, -14, 2], 0), (![0, -8, -14, 2], 0), (![0, -22, -15, 1], 0),
          (![4, -22, -15, 1], 0), (![0, -7, -7, 7], 0), (![4, -21, -16, 1], 0),
          (![3, -24, -11, 1], 0), (![16, -8, -11, 1], 0), (![6, 12, -6, 6], 0),
          (![0, 16, -4, 4], 0), (![4, -18, -17, 1], 0), (![0, -6, -15, 3], 0),
          (![2, -15, -17, 1], 0), (![2, -21, -18, 1], 0), (![6, -26, -15, 1], 0),
          (![5, -14, -17, 1], 0), (![0, -8, -8, 8], 0), (![2, -24, -18, 2], 0),
          (![2, -12, -17, 1], 0), (![1, -20, -19, 1], 0), (![1, -25, -19, 1], 0),
          (![7, -26, -18, 1], 0), (![2, -18, -19, 1], 0), (![7, 14, -7, 7], 0),
          (![0, -28, -14, 2], 0), (![0, -24, -20, 2], 0), (![12, -6, -15, 3], 0),
          (![7, -10, -17, 1], 0), (![4, -27, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -9, -9, 9], 0), (![2, -14, -19, 1], 0), (![3, -24, -21, 1], 0),
          (![8, -24, -20, 2], 0), (![14, -16, -18, 2], 0), (![6, -24, -21, 1], 0),
          (![6, -28, -21, 1], 0), (![1, -19, -21, 1], 0), (![0, -28, -22, 1], 0),
          (![1, -18, -21, 1], 0), (![10, -26, -21, 1], 0), (![2, -28, -22, 2], 0),
          (![8, 16, -8, 8], 0), (![12, -14, -19, 1], 0), (![8, -18, -21, 1], 0),
          (![6, -15, -21, 3], 0), (![9, -29, -22, 1], 0), (![6, -10, -19, 1], 0),
          (![0, -12, -21, 3], 0), (![0, -8, -20, 4], 0), (![2, -16, -22, 2], 0),
          (![3, -14, -21, 1], 0), (![10, -16, -21, 1], 0), (![3, -30, -24, 1], 0),
          (![3, -32, -24, 1], 0), (![16, -28, -21, 1], 0), (![7, -8, -19, 1], 0),
          (![10, -32, -22, 2], 0), (![8, -28, -24, 2], 0), (![0, -30, -25, 1], 0),
          (![4, -30, -25, 1], 0), (![7, -34, -24, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -11, -11, 11], 0), (![9, 18, -9, 9], 0), (![6, -26, -25, 1], 0),
          (![0, -36, -24, 2], 0), (![0, 24, -6, 6], 0), (![8, -26, -25, 1], 0),
          (![0, -22, -25, 1], 0), (![3, -34, -26, 1], 0), (![0, -36, -26, 1], 0),
          (![5, -22, -25, 1], 0), (![18, -34, -21, 1], 0), (![10, -12, -22, 2], 0),
          (![16, -8, -20, 4], 0), (![0, -34, -27, 1], 0), (![4, -34, -27, 1], 0),
          (![5, -33, -27, 1], 0), (![2, -37, -27, 1], 0), (![4, -28, -27, 1], 0),
          (![11, -40, -19, 1], 0), (![0, -12, -12, 12], 0), (![2, -8, -22, 2], 0),
          (![0, -42, -25, 1], 0), (![3, -36, -27, 3], 0), (![10, -29, -27, 1], 0),
          (![4, -17, -25, 1], 0), (![4, -24, -27, 1], 0), (![7, -40, -27, 1], 0),
          (![12, 0, -18, 2], 0), (![4, -38, -28, 2], 0), (![14, -20, -25, 1], 0),
          (![1, -32, -29, 1], 0), (![3, -37, -29, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -39, -29, 1], 0), (![1, -30, -29, 1], 0), (![3, -40, -29, 1], 0),
          (![6, -40, -28, 2], 0), (![20, -12, -22, 2], 0), (![0, -42, -21, 3], 0),
          (![3, -42, -29, 1], 0), (![0, -13, -13, 13], 0), (![0, -36, -30, 3], 0),
          (![0, 28, -7, 7], 0), (![15, -24, -27, 1], 0), (![0, -40, -30, 2], 0),
          (![8, -20, -28, 4], 0), (![13, -32, -29, 1], 0), (![4, -18, -27, 1], 0),
          (![10, -37, -30, 1], 0), (![3, -39, -31, 1], 0), (![11, 22, -11, 11], 0),
          (![6, -38, -31, 1], 0), (![0, -16, -28, 4], 0), (![0, -44, -30, 2], 0),
          (![8, -38, -31, 1], 0), (![1, -44, -31, 1], 0), (![12, -36, -30, 3], 0),
          (![0, -39, -32, 1], 0), (![20, -24, -27, 1], 0), (![21, -24, -27, 3], 0),
          (![8, -44, -30, 2], 0), (![0, -14, -14, 14], 0), (![1, -28, -31, 1], 0),
          (![22, -40, -27, 1], 0), (![4, -44, -32, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![13, -33, -31, 1], 0), (![11, -44, -31, 1], 0), (![3, -48, -31, 1], 0),
          (![8, -42, -32, 2], 0), (![6, -48, -22, 2], 0), (![2, -36, -33, 1], 0),
          (![16, -34, -31, 1], 0), (![7, -41, -33, 1], 0), (![4, -48, -32, 1], 0),
          (![3, -42, -33, 3], 0), (![9, -26, -31, 1], 0), (![32, -16, -22, 2], 0),
          (![12, 24, -12, 12], 0), (![7, -46, -33, 1], 0), (![6, -24, -31, 1], 0),
          (![1, -45, -34, 1], 0), (![12, -47, -32, 1], 0), (![12, -36, -33, 1], 0),
          (![16, -28, -31, 1], 0), (![0, 32, -8, 8], 0), (![8, -36, -34, 2], 0),
          (![12, -46, -33, 1], 0), (![0, -42, -35, 1], 0), (![1, -41, -35, 1], 0),
          (![7, -48, -34, 1], 0), (![1, -46, -35, 1], 0), (![5, -54, -27, 1], 0),
          (![0, -12, -30, 6], 0), (![4, -30, -34, 2], 0), (![1, -36, -35, 1], 0),
          (![3, -24, -33, 3], 0), (![0, -35, -35, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -35, -35, 1], 0), (![2, -26, -33, 1], 0), (![5, -50, -35, 1], 0),
          (![4, -42, -36, 2], 0), (![12, -52, -30, 2], 0), (![7, -26, -33, 1], 0),
          (![11, -54, -31, 1], 0), (![3, -49, -36, 1], 0), (![8, -51, -35, 1], 0),
          (![4, -32, -35, 1], 0), (![13, 26, -13, 13], 0), (![10, -28, -34, 2], 0),
          (![0, -16, -16, 16], 0), (![15, -48, -33, 3], 0), (![5, -44, -37, 1], 0),
          (![0, -49, -37, 1], 0), (![12, -42, -36, 3], 0), (![2, -50, -37, 1], 0),
          (![16, -36, -35, 1], 0), (![4, -48, -36, 4], 0), (![4, -24, -34, 2], 0),
          (![2, -52, -37, 1], 0), (![10, -48, -37, 1], 0), (![0, -53, -37, 1], 0),
          (![4, -53, -37, 1], 0), (![7, -52, -37, 1], 0), (![9, -38, -37, 1], 0),
          (![2, -40, -38, 2], 0), (![2, -50, -38, 2], 0), (![12, -50, -37, 1], 0),
          (![0, -34, -37, 1], 0), (![0, -54, -36, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -46, -36, 1], 0), (![5, -34, -37, 1], 0), (![0, 36, -9, 9], 0),
          (![14, -52, -36, 2], 0), (![4, -36, -38, 2], 0), (![2, -44, -39, 1], 0),
          (![1, -52, -39, 1], 0), (![0, -17, -17, 17], 0), (![2, -53, -39, 1], 0),
          (![7, -44, -39, 1], 0), (![2, -54, -39, 1], 0), (![14, 28, -14, 14], 0),
          (![0, -56, -28, 4], 0), (![8, -42, -39, 1], 0), (![6, -40, -39, 1], 0),
          (![0, -50, -40, 1], 0), (![0, -52, -40, 1], 0), (![15, -18, -33, 3], 0),
          (![13, -50, -39, 1], 0), (![0, -48, -40, 4], 0), (![24, -12, -30, 6], 0),
          (![7, -38, -39, 1], 0), (![12, -54, -39, 1], 0), (![4, -55, -40, 1], 0),
          (![3, -56, -40, 1], 0), (![0, -28, -37, 1], 0), (![4, -28, -37, 1], 0),
          (![14, -20, -34, 2], 0), (![8, -54, -40, 2], 0), (![0, -46, -41, 1], 0),
          (![0, -14, -35, 7], 0), (![18, -45, -39, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -49, -41, 1], 0), (![0, -56, -41, 1], 0), (![4, -56, -41, 1], 0),
          (![0, -18, -18, 18], 0), (![4, -28, -38, 2], 0), (![6, -64, -31, 1], 0),
          (![3, -12, -33, 3], 0), (![0, -41, -41, 1], 0), (![0, -54, -42, 1], 0),
          (![6, -58, -41, 1], 0), (![11, -44, -41, 1], 0), (![6, -48, -42, 2], 0),
          (![16, -48, -40, 4], 0), (![22, -44, -39, 1], 0), (![13, -44, -41, 1], 0),
          (![0, -58, -42, 1], 0), (![4, -58, -42, 1], 0), (![1, -38, -41, 1], 0),
          (![1, -30, -39, 1], 0), (![28, -32, -36, 4], 0), (![12, -48, -42, 2], 0),
          (![18, 0, -27, 3], 0), (![2, -56, -43, 1], 0), (![1, -63, -41, 1], 0),
          (![6, -57, -42, 3], 0), (![0, -36, -41, 1], 0), (![2, -46, -43, 1], 0),
          (![12, -56, -42, 2], 0), (![2, -38, -42, 2], 0), (![11, -30, -39, 1], 0),
          (![7, -46, -43, 1], 0), (![7, -62, -42, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -19, -19, 19], 0), (![8, -64, -41, 1], 0), (![12, -56, -43, 1], 0),
          (![0, -56, -44, 2], 0), (![2, -36, -42, 2], 0), (![0, -66, -41, 1], 0),
          (![12, -46, -43, 1], 0), (![9, -60, -42, 3], 0), (![3, -60, -44, 1], 0),
          (![23, -60, -39, 1], 0), (![30, -18, -33, 3], 0), (![20, -52, -42, 2], 0),
          (![4, -56, -44, 4], 0), (![11, -34, -41, 1], 0), (![1, -56, -45, 1], 0),
          (![0, -57, -45, 1], 0), (![1, -51, -45, 1], 0), (![4, -52, -45, 1], 0),
          (![0, -60, -45, 1], 0), (![16, 32, -16, 16], 0), (![24, -28, -38, 2], 0),
          (![5, -60, -45, 1], 0), (![0, -62, -45, 1], 0), (![10, -55, -45, 1], 0),
          (![16, -57, -44, 1], 0), (![0, -60, -45, 3], 0), (![1, -46, -45, 1], 0),
          (![16, -36, -42, 2], 0), (![12, -30, -42, 6], 0), (![13, -56, -45, 1], 0),
          (![2, -36, -43, 1], 0), (![0, -65, -45, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -59, -46, 1], 0), (![28, -44, -41, 1], 0), (![1, -66, -45, 1], 0),
          (![18, -58, -44, 2], 0), (![12, -20, -38, 2], 0), (![11, -46, -45, 1], 0),
          (![1, -28, -41, 1], 0), (![3, -64, -46, 1], 0), (![10, -61, -46, 1], 0),
          (![13, -46, -45, 1], 0), (![5, -42, -45, 1], 0), (![0, -24, -42, 6], 0),
          (![0, -16, -40, 8], 0), (![28, -14, -35, 7], 0), (![0, -66, -45, 3], 0),
          (![0, -63, -47, 1], 0), (![4, -63, -47, 1], 0), (![0, -64, -47, 1], 0),
          (![0, 44, -11, 11], 0), (![4, -32, -44, 4], 0), (![6, -28, -42, 2], 0),
          (![4, -70, -45, 1], 0), (![7, -50, -47, 1], 0), (![5, -49, -47, 1], 0),
          (![8, -68, -46, 1], 0), (![4, -48, -47, 1], 0), (![17, 34, -17, 17], 0),
          (![20, -32, -42, 2], 0), (![6, -60, -48, 2], 0), (![12, -66, -45, 3], 0),
          (![5, -68, -47, 1], 0), (![7, -47, -47, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block011Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -21, -21, 21], 0), (![37, -38, -39, 1], 0), (![24, -60, -45, 1], 0),
          (![6, -64, -48, 2], 0), (![32, -56, -42, 2], 0), (![10, -68, -47, 1], 0),
          (![1, -60, -49, 1], 0), (![2, -59, -49, 1], 0), (![2, -63, -49, 1], 0),
          (![0, -76, -41, 1], 0), (![6, -62, -49, 1], 0), (![14, -16, -38, 2], 0),
          (![20, -64, -44, 4], 0), (![8, -62, -49, 1], 0), (![10, -44, -47, 1], 0),
          (![12, -63, -48, 3], 0), (![8, -65, -49, 1], 0), (![3, -52, -49, 1], 0),
          (![9, -72, -33, 3], 0), (![16, -56, -48, 4], 0), (![0, -60, -50, 2], 0),
          (![13, -60, -49, 1], 0), (![3, -50, -49, 1], 0), (![4, -62, -50, 1], 0),
          (![6, -61, -50, 1], 0), (![6, -50, -49, 1], 0), (![6, -70, -49, 1], 0),
          (![8, -60, -50, 2], 0), (![14, -68, -48, 2], 0), (![2, -48, -49, 1], 0),
          (![1, -72, -49, 1], 0), (![8, -66, -50, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block011_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 11
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block012Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -65, -50, 1], 0), (![48, -24, -33, 3], 0), (![18, -62, -49, 1], 0),
          (![0, -22, -22, 22], 0), (![18, 36, -18, 18], 0), (![1, -64, -51, 1], 0),
          (![0, -66, -51, 1], 0), (![3, -59, -51, 1], 0), (![0, -72, -50, 1], 0),
          (![5, -66, -51, 1], 0), (![0, -56, -51, 1], 0), (![12, -52, -50, 2], 0),
          (![0, -72, -48, 4], 0), (![5, -56, -51, 1], 0), (![2, -44, -49, 1], 0),
          (![6, -69, -51, 1], 0), (![0, -71, -51, 1], 0), (![18, -50, -49, 1], 0),
          (![6, -54, -51, 1], 0), (![0, 48, -12, 12], 0), (![16, -52, -50, 2], 0),
          (![8, -54, -51, 1], 0), (![12, -54, -51, 3], 0), (![0, -68, -52, 1], 0),
          (![0, -69, -52, 1], 0), (![1, -42, -49, 1], 0), (![1, -74, -51, 1], 0),
          (![0, -44, -50, 2], 0), (![6, -68, -52, 2], 0), (![16, -58, -51, 1], 0),
          (![8, -42, -49, 1], 0), (![7, -70, -52, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block012_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 12
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block013Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -65, -52, 1], 0), (![7, -80, -47, 1], 0), (![0, -76, -51, 1], 0),
          (![0, -72, -52, 2], 0), (![10, -44, -50, 2], 0), (![0, -18, -45, 9], 0),
          (![17, -44, -49, 1], 0), (![0, -23, -23, 23], 0), (![6, -45, -51, 3], 0),
          (![13, -74, -51, 1], 0), (![8, -48, -51, 1], 0), (![36, -68, -42, 2], 0),
          (![20, -24, -44, 4], 0), (![3, -78, -51, 1], 0), (![0, -46, -51, 1], 0),
          (![14, -35, -49, 7], 0), (![21, -69, -51, 1], 0), (![19, 38, -19, 19], 0),
          (![2, -38, -49, 1], 0), (![32, -16, -40, 8], 0), (![0, -68, -54, 2], 0),
          (![17, -80, -47, 1], 0), (![11, -78, -51, 1], 0), (![6, -63, -54, 3], 0),
          (![7, -68, -54, 1], 0), (![6, -82, -49, 1], 0), (![18, -78, -45, 3], 0),
          (![8, -68, -54, 2], 0), (![10, -66, -54, 2], 0), (![6, -44, -51, 1], 0),
          (![25, -56, -51, 1], 0), (![8, -72, -54, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block013_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 13
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block014Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -75, -54, 1], 0), (![19, -76, -51, 1], 0), (![0, -28, -49, 7], 0),
          (![4, -74, -54, 2], 0), (![8, -56, -54, 2], 0), (![0, -70, -55, 1], 0),
          (![4, -70, -55, 1], 0), (![3, -71, -55, 1], 0), (![15, -78, -52, 1], 0),
          (![15, -42, -51, 3], 0), (![5, -62, -55, 1], 0), (![22, -80, -38, 2], 0),
          (![0, -24, -24, 24], 0), (![19, -46, -51, 1], 0), (![5, -60, -55, 1], 0),
          (![4, -75, -55, 1], 0), (![11, -71, -55, 1], 0), (![3, -76, -55, 1], 0),
          (![13, -66, -55, 1], 0), (![4, -16, -44, 4], 0), (![0, -84, -50, 2], 0),
          (![10, -60, -55, 1], 0), (![25, -76, -51, 1], 0), (![4, -71, -56, 1], 0),
          (![3, -73, -56, 1], 0), (![0, 52, -13, 13], 0), (![11, -76, -55, 1], 0),
          (![6, -72, -54, 6], 0), (![20, -58, -54, 2], 0), (![14, -60, -55, 1], 0),
          (![6, -36, -51, 3], 0), (![4, -76, -56, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block014_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 14
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block015Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![15, -75, -55, 1], 0), (![5, -86, -51, 1], 0), (![11, -56, -55, 1], 0),
          (![8, -34, -50, 2], 0), (![8, -48, -54, 2], 0), (![9, -80, -55, 1], 0),
          (![2, -72, -57, 1], 0), (![0, -73, -57, 1], 0), (![4, -73, -57, 1], 0),
          (![0, -52, -55, 1], 0), (![0, -64, -57, 1], 0), (![14, -80, -54, 2], 0),
          (![24, 0, -36, 4], 0), (![3, -60, -57, 3], 0), (![10, -68, -57, 1], 0),
          (![5, -63, -57, 1], 0), (![3, -75, -57, 3], 0), (![10, -74, -57, 1], 0),
          (![5, -78, -57, 1], 0), (![8, -76, -56, 4], 0), (![28, -40, -50, 2], 0),
          (![2, -60, -57, 1], 0), (![2, -80, -57, 1], 0), (![2, -71, -58, 1], 0),
          (![15, -69, -57, 1], 0), (![7, -60, -57, 1], 0), (![7, -80, -57, 1], 0),
          (![2, -64, -58, 2], 0), (![6, -74, -58, 2], 0), (![4, -58, -57, 1], 0),
          (![17, -72, -57, 1], 0), (![21, -78, -54, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block015_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 15
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block016Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -59, -57, 1], 0), (![12, -60, -57, 1], 0), (![6, -54, -57, 3], 0),
          (![4, -78, -58, 2], 0), (![2, -60, -58, 2], 0), (![19, -82, -55, 1], 0),
          (![19, -74, -57, 1], 0), (![2, -81, -58, 1], 0), (![2, -73, -59, 1], 0),
          (![1, -70, -59, 1], 0), (![13, -86, -55, 1], 0), (![6, -80, -58, 2], 0),
          (![12, -80, -56, 4], 0), (![7, -74, -59, 1], 0), (![8, -70, -59, 1], 0),
          (![6, -77, -59, 1], 0), (![1, -65, -59, 1], 0), (![21, 42, -21, 21], 0),
          (![3, -80, -59, 1], 0), (![40, -24, -44, 4], 0), (![0, -84, -42, 6], 0),
          (![6, -80, -59, 1], 0), (![13, -72, -59, 1], 0), (![11, -67, -59, 1], 0),
          (![3, -89, -56, 1], 0), (![1, -62, -59, 1], 0), (![6, -82, -59, 1], 0),
          (![6, -84, -58, 2], 0), (![0, -26, -26, 26], 0), (![8, -82, -59, 1], 0),
          (![2, -84, -59, 1], 0), (![7, -83, -59, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block016_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 16
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block017Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -80, -60, 1], 0), (![3, -60, -59, 1], 0), (![7, -84, -59, 1], 0),
          (![0, -72, -60, 6], 0), (![0, 56, -14, 14], 0), (![44, -66, -51, 1], 0),
          (![36, -18, -45, 9], 0), (![4, -82, -60, 1], 0), (![8, -81, -60, 1], 0),
          (![2, -58, -59, 1], 0), (![11, -60, -59, 1], 0), (![30, -48, -54, 2], 0),
          (![0, -80, -60, 4], 0), (![3, -74, -61, 1], 0), (![3, -78, -61, 1], 0),
          (![1, -79, -61, 1], 0), (![5, -71, -61, 1], 0), (![6, -78, -61, 1], 0),
          (![18, -82, -59, 1], 0), (![16, -40, -56, 8], 0), (![26, -64, -58, 2], 0),
          (![21, -30, -51, 3], 0), (![6, -68, -61, 1], 0), (![1, -83, -61, 1], 0),
          (![12, -81, -60, 3], 0), (![8, -68, -61, 1], 0), (![3, -84, -61, 1], 0),
          (![8, -36, -54, 2], 0), (![20, -74, -60, 2], 0), (![6, -84, -61, 1], 0),
          (![1, -64, -61, 1], 0), (![0, -78, -62, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block017_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 17
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block018Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -78, -62, 1], 0), (![10, -66, -61, 1], 0), (![5, -86, -61, 1], 0),
          (![6, -78, -62, 2], 0), (![22, 44, -22, 22], 0), (![11, -90, -59, 1], 0),
          (![1, -92, -59, 1], 0), (![0, -27, -27, 27], 0), (![0, -84, -62, 1], 0),
          (![3, -88, -61, 1], 0), (![6, -42, -57, 3], 0), (![12, -76, -62, 2], 0),
          (![0, -32, -56, 8], 0), (![13, -64, -61, 1], 0), (![18, -68, -61, 1], 0),
          (![10, -83, -62, 1], 0), (![12, -82, -62, 1], 0), (![14, -86, -61, 1], 0),
          (![11, -88, -61, 1], 0), (![0, -88, -60, 4], 0), (![16, -76, -62, 2], 0),
          (![18, -84, -61, 1], 0), (![13, -88, -61, 1], 0), (![4, -88, -62, 1], 0),
          (![5, -91, -61, 1], 0), (![9, -72, -63, 3], 0), (![6, -50, -59, 1], 0),
          (![2, -88, -62, 2], 0), (![24, -72, -60, 6], 0), (![8, -50, -59, 1], 0),
          (![8, -58, -61, 1], 0), (![10, -91, -61, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block018_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 18
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block019Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -89, -62, 1], 0), (![28, -60, -59, 1], 0), (![33, -70, -59, 1], 0),
          (![0, -78, -64, 2], 0), (![40, -48, -54, 2], 0), (![18, -52, -59, 1], 0),
          (![5, -56, -61, 1], 0), (![3, -82, -64, 1], 0), (![7, -79, -64, 1], 0),
          (![40, -68, -57, 1], 0), (![6, -94, -61, 1], 0), (![42, -48, -54, 6], 0),
          (![16, -88, -60, 4], 0), (![8, -94, -61, 1], 0), (![18, -72, -63, 3], 0),
          (![11, -80, -64, 1], 0), (![3, -87, -64, 1], 0), (![1, -54, -61, 1], 0),
          (![2, -98, -59, 1], 0), (![0, -28, -28, 28], 0), (![2, -56, -62, 2], 0),
          (![0, -22, -55, 11], 0), (![5, -96, -61, 1], 0), (![7, -88, -64, 1], 0),
          (![0, -77, -65, 1], 0), (![4, -80, -65, 1], 0), (![23, 46, -23, 23], 0),
          (![44, -80, -54, 2], 0), (![8, -88, -64, 2], 0), (![18, -84, -63, 3], 0),
          (![3, -86, -65, 1], 0), (![8, -90, -64, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block019_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 19
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block020Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -57, -63, 3], 0), (![0, -72, -65, 1], 0), (![4, -72, -65, 1], 0),
          (![26, -66, -62, 2], 0), (![22, -88, -62, 2], 0), (![14, -96, -61, 1], 0),
          (![7, -84, -63, 7], 0), (![6, -71, -65, 1], 0), (![10, -87, -65, 1], 0),
          (![5, -70, -65, 1], 0), (![5, -90, -65, 1], 0), (![6, -96, -62, 2], 0),
          (![16, -84, -64, 4], 0), (![11, -98, -61, 1], 0), (![22, -48, -59, 1], 0),
          (![0, -84, -66, 3], 0), (![4, -86, -66, 1], 0), (![4, -92, -65, 1], 0),
          (![3, -54, -63, 3], 0), (![12, -96, -44, 4], 0), (![4, -72, -66, 2], 0),
          (![18, -76, -65, 1], 0), (![3, -66, -65, 1], 0), (![11, -84, -66, 1], 0),
          (![6, -89, -66, 1], 0), (![6, -66, -65, 1], 0), (![1, -42, -59, 1], 0),
          (![32, -68, -62, 2], 0), (![14, -82, -66, 2], 0), (![23, -54, -61, 1], 0),
          (![21, -76, -65, 1], 0), (![0, -83, -67, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block020_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 20
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block021Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -29, -29, 29], 0), (![30, -78, -63, 3], 0), (![3, -96, -65, 1], 0),
          (![8, -96, -64, 2], 0), (![6, -84, -66, 6], 0), (![6, -96, -65, 1], 0),
          (![5, -88, -67, 1], 0), (![7, -87, -67, 1], 0), (![5, -89, -67, 1], 0),
          (![2, -90, -67, 1], 0), (![10, -78, -67, 1], 0), (![18, -52, -62, 2], 0),
          (![64, -32, -44, 4], 0), (![7, -90, -67, 1], 0), (![2, -92, -67, 1], 0),
          (![5, -73, -67, 1], 0), (![4, -96, -66, 1], 0), (![9, -74, -67, 1], 0),
          (![7, -92, -67, 1], 0), (![24, 48, -24, 24], 0), (![14, -92, -66, 2], 0),
          (![0, -94, -67, 1], 0), (![36, -42, -57, 3], 0), (![14, -89, -67, 1], 0),
          (![7, -86, -68, 1], 0), (![0, -100, -65, 1], 0), (![12, -92, -67, 1], 0),
          (![12, -48, -62, 2], 0), (![2, -90, -68, 2], 0), (![15, -74, -67, 1], 0),
          (![10, -60, -65, 1], 0), (![19, -79, -67, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block021_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 21
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block022Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -91, -68, 1], 0), (![4, -68, -67, 1], 0), (![19, -88, -67, 1], 0),
          (![24, -94, -64, 2], 0), (![24, -72, -66, 2], 0), (![24, -54, -63, 3], 0),
          (![0, -98, -67, 1], 0), (![21, -93, -66, 1], 0), (![18, -45, -63, 9], 0),
          (![1, -82, -69, 1], 0), (![5, -106, -61, 1], 0), (![32, -56, -62, 2], 0),
          (![0, 64, -16, 16], 0), (![3, -90, -69, 1], 0), (![6, -80, -69, 1], 0),
          (![7, -89, -69, 1], 0), (![7, -96, -68, 1], 0), (![3, -92, -69, 1], 0),
          (![15, -68, -67, 1], 0), (![16, -72, -68, 4], 0), (![24, -92, -66, 2], 0),
          (![0, -98, -49, 7], 0), (![11, -90, -69, 1], 0), (![27, -87, -66, 3], 0),
          (![1, -95, -69, 1], 0), (![14, -106, -61, 1], 0), (![18, -30, -57, 3], 0),
          (![0, -84, -70, 2], 0), (![2, -82, -70, 2], 0), (![10, -64, -67, 1], 0),
          (![7, -74, -69, 1], 0), (![0, -90, -70, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block022_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 22
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block023Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -91, -70, 1], 0), (![16, -80, -69, 1], 0), (![3, -72, -69, 1], 0),
          (![14, -96, -68, 2], 0), (![2, -92, -70, 2], 0), (![6, -72, -69, 1], 0),
          (![12, -74, -69, 1], 0), (![11, -86, -70, 1], 0), (![0, -84, -70, 7], 0),
          (![0, -36, -63, 9], 0), (![1, -70, -69, 1], 0), (![10, -108, -54, 2], 0),
          (![0, -24, -60, 12], 0), (![1, -100, -69, 1], 0), (![2, -60, -67, 1], 0),
          (![13, -91, -70, 1], 0), (![9, -95, -70, 1], 0), (![21, -90, -69, 1], 0),
          (![3, -88, -71, 1], 0), (![8, -60, -68, 4], 0), (![2, -72, -70, 2], 0),
          (![6, -88, -71, 1], 0), (![6, -84, -71, 1], 0), (![1, -93, -71, 1], 0),
          (![10, -97, -70, 1], 0), (![1, -94, -71, 1], 0), (![10, -86, -71, 1], 0),
          (![6, -48, -66, 6], 0), (![0, -70, -70, 2], 0), (![8, -102, -69, 1], 0),
          (![9, -42, -63, 3], 0), (![9, -81, -71, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block023_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 23
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block024Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -31, -31, 31], 0), (![12, -68, -69, 1], 0), (![6, -78, -71, 1], 0),
          (![8, -70, -70, 2], 0), (![4, -52, -66, 2], 0), (![3, -98, -71, 1], 0),
          (![10, -96, -71, 1], 0), (![0, -89, -72, 1], 0), (![4, -89, -72, 1], 0),
          (![16, -84, -71, 1], 0), (![4, -108, -67, 1], 0), (![10, -100, -70, 2], 0),
          (![8, -84, -72, 4], 0), (![30, -48, -63, 3], 0), (![3, -74, -71, 1], 0),
          (![13, -101, -70, 1], 0), (![9, -90, -72, 3], 0), (![6, -74, -71, 1], 0),
          (![13, -98, -71, 1], 0), (![24, -104, -60, 4], 0), (![14, -52, -66, 2], 0),
          (![16, -78, -71, 1], 0), (![14, -76, -71, 1], 0), (![4, -98, -72, 1], 0),
          (![0, -99, -72, 1], 0), (![15, -76, -71, 1], 0), (![18, -78, -71, 1], 0),
          (![22, -108, -62, 2], 0), (![6, -98, -72, 2], 0), (![22, -68, -69, 1], 0),
          (![1, -104, -71, 1], 0), (![9, -96, -72, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block024_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 24
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block025Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -100, -72, 1], 0), (![5, -54, -67, 1], 0), (![48, -84, -63, 3], 0),
          (![16, -102, -70, 2], 0), (![8, -64, -70, 2], 0), (![23, -94, -71, 1], 0),
          (![12, -110, -67, 1], 0), (![1, -69, -71, 1], 0), (![0, -103, -72, 1], 0),
          (![0, 68, -17, 17], 0), (![3, -60, -69, 1], 0), (![26, 52, -26, 26], 0),
          (![20, -56, -68, 4], 0), (![1, -68, -71, 1], 0), (![3, -110, -69, 1], 0),
          (![4, -104, -72, 1], 0), (![12, -102, -72, 1], 0), (![21, -24, -57, 3], 0),
          (![8, -68, -71, 1], 0), (![0, -32, -32, 32], 0), (![30, -96, -66, 6], 0),
          (![22, -64, -69, 1], 0), (![44, -22, -55, 11], 0), (![28, -84, -70, 7], 0),
          (![1, -97, -74, 1], 0), (![12, -112, -67, 1], 0), (![14, -106, -71, 1], 0),
          (![10, -88, -74, 2], 0), (![0, -98, -74, 2], 0), (![15, -106, -71, 1], 0),
          (![1, -112, -69, 1], 0), (![7, -98, -74, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block025_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 25
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block026Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -100, -74, 1], 0), (![9, -66, -71, 1], 0), (![10, -66, -71, 1], 0),
          (![24, -84, -72, 6], 0), (![4, -100, -74, 2], 0), (![13, -108, -71, 1], 0),
          (![0, -90, -75, 3], 0), (![3, -102, -74, 1], 0), (![16, -92, -74, 1], 0),
          (![0, -92, -75, 1], 0), (![49, -56, -63, 7], 0), (![32, -72, -70, 2], 0),
          (![8, -96, -72, 8], 0), (![15, -66, -71, 1], 0), (![6, -96, -75, 1], 0),
          (![4, -87, -75, 1], 0), (![11, -102, -74, 1], 0), (![8, -96, -75, 1], 0),
          (![0, -100, -75, 1], 0), (![8, -48, -68, 4], 0), (![4, -104, -74, 2], 0),
          (![12, -90, -75, 3], 0), (![13, -64, -71, 1], 0), (![15, -108, -72, 1], 0),
          (![21, -102, -72, 3], 0), (![23, -68, -71, 1], 0), (![5, -102, -75, 1], 0),
          (![20, -96, -74, 2], 0), (![0, -106, -74, 2], 0), (![15, -90, -75, 1], 0),
          (![19, -114, -67, 1], 0), (![16, -91, -75, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block026_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 26
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block027Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -96, -76, 1], 0), (![0, -80, -75, 1], 0), (![4, -80, -75, 1], 0),
          (![8, -106, -74, 2], 0), (![14, -104, -74, 2], 0), (![16, -86, -75, 1], 0),
          (![18, -96, -75, 1], 0), (![0, -33, -33, 33], 0), (![0, -101, -76, 1], 0),
          (![14, -102, -75, 1], 0), (![27, 54, -27, 27], 0), (![18, -76, -74, 2], 0),
          (![4, -80, -76, 4], 0), (![8, -106, -75, 1], 0), (![0, -26, -65, 13], 0),
          (![3, -103, -76, 1], 0), (![5, -77, -75, 1], 0), (![19, -100, -75, 1], 0),
          (![13, -114, -71, 1], 0), (![4, -100, -76, 4], 0), (![24, -100, -74, 2], 0),
          (![40, -86, -71, 1], 0), (![0, -94, -77, 1], 0), (![0, -93, -77, 1], 0),
          (![4, -93, -77, 1], 0), (![18, -78, -75, 3], 0), (![2, -90, -77, 1], 0),
          (![0, -68, -74, 2], 0), (![0, -108, -72, 6], 0), (![4, -110, -75, 1], 0),
          (![7, -90, -77, 1], 0), (![19, -96, -76, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block027_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 27
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block028Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -87, -77, 1], 0), (![10, -98, -77, 1], 0), (![9, -110, -75, 1], 0),
          (![38, -92, -72, 2], 0), (![10, -68, -74, 2], 0), (![9, -88, -77, 1], 0),
          (![5, -104, -77, 1], 0), (![3, -109, -76, 1], 0), (![9, -103, -77, 1], 0),
          (![0, -84, -77, 1], 0), (![4, -84, -77, 1], 0), (![0, 72, -18, 18], 0),
          (![28, -104, -72, 4], 0), (![10, -104, -77, 1], 0), (![24, -78, -75, 3], 0),
          (![2, -107, -77, 1], 0), (![0, -111, -76, 1], 0), (![2, -82, -77, 1], 0),
          (![0, -108, -77, 1], 0), (![8, -72, -76, 4], 0), (![4, -88, -78, 2], 0),
          (![5, -108, -77, 1], 0), (![19, -98, -77, 1], 0), (![0, -109, -77, 1], 0),
          (![4, -109, -77, 1], 0), (![7, -98, -77, 7], 0), (![5, -70, -75, 1], 0),
          (![2, -104, -78, 2], 0), (![0, -34, -34, 34], 0), (![0, -66, -75, 3], 0),
          (![31, -86, -75, 1], 0), (![22, -95, -77, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block028_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 28
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block029Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -102, -78, 3], 0), (![10, -70, -75, 1], 0), (![19, -104, -77, 1], 0),
          (![4, -106, -78, 2], 0), (![14, -88, -78, 2], 0), (![4, -78, -77, 1], 0),
          (![1, -100, -79, 1], 0), (![3, -95, -79, 1], 0), (![2, -93, -79, 1], 0),
          (![1, -102, -79, 1], 0), (![3, -92, -79, 1], 0), (![4, -108, -78, 2], 0),
          (![28, 56, -28, 28], 0), (![2, -104, -79, 1], 0), (![3, -90, -79, 1], 0),
          (![0, -108, -78, 3], 0), (![2, -89, -79, 1], 0), (![6, -90, -79, 1], 0),
          (![15, -66, -75, 3], 0), (![0, -112, -56, 8], 0), (![16, -84, -78, 2], 0),
          (![13, -100, -79, 1], 0), (![15, -78, -77, 1], 0), (![3, -87, -79, 1], 0),
          (![2, -115, -77, 1], 0), (![12, -104, -79, 1], 0), (![10, -114, -77, 1], 0),
          (![12, -80, -78, 2], 0), (![0, -100, -80, 2], 0), (![4, -74, -77, 1], 0),
          (![16, -102, -79, 1], 0), (![0, -102, -80, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block029_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 29
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block030Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -102, -80, 1], 0), (![54, -102, -63, 3], 0), (![6, -110, -79, 1], 0),
          (![0, -104, -80, 2], 0), (![30, -36, -66, 6], 0), (![8, -110, -79, 1], 0),
          (![25, -108, -77, 1], 0), (![3, -106, -80, 1], 0), (![0, -107, -80, 1], 0),
          (![3, -112, -79, 1], 0), (![1, -82, -79, 1], 0), (![26, -100, -78, 2], 0),
          (![0, -96, -80, 8], 0), (![0, -118, -77, 1], 0), (![21, -92, -79, 1], 0),
          (![19, -116, -76, 1], 0), (![11, -106, -80, 1], 0), (![52, -68, -69, 1], 0),
          (![2, -114, -79, 1], 0), (![48, -24, -60, 12], 0), (![14, -76, -78, 2], 0),
          (![1, -80, -79, 1], 0), (![0, -102, -81, 3], 0), (![1, -103, -81, 1], 0),
          (![6, -99, -81, 1], 0), (![3, -104, -81, 1], 0), (![1, -94, -81, 1], 0),
          (![24, -108, -78, 2], 0), (![8, -110, -80, 2], 0), (![4, -106, -81, 1], 0),
          (![9, -96, -81, 1], 0), (![20, -100, -80, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block030_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 30
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block031Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -111, -80, 1], 0), (![3, -108, -81, 1], 0), (![9, -106, -81, 1], 0),
          (![6, -112, -80, 2], 0), (![0, -56, -74, 2], 0), (![12, -102, -81, 3], 0),
          (![13, -104, -81, 1], 0), (![11, -93, -81, 1], 0), (![15, -99, -81, 3], 0),
          (![13, -94, -81, 1], 0), (![11, -108, -81, 1], 0), (![8, -56, -74, 2], 0),
          (![28, -40, -68, 4], 0), (![12, -78, -79, 1], 0), (![6, -88, -81, 1], 0),
          (![0, -104, -82, 1], 0), (![2, -105, -82, 1], 0), (![29, 58, -29, 29], 0),
          (![0, 76, -19, 19], 0), (![16, -108, -80, 4], 0), (![0, -92, -82, 2], 0),
          (![4, -86, -81, 1], 0), (![3, -114, -81, 1], 0), (![6, -111, -81, 3], 0),
          (![16, -109, -81, 1], 0), (![6, -114, -81, 1], 0), (![12, -84, -81, 3], 0),
          (![0, -28, -70, 14], 0), (![36, -90, -78, 2], 0), (![1, -84, -81, 1], 0),
          (![40, -110, -75, 1], 0), (![7, -110, -82, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block031_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 31
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block032Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -109, -82, 1], 0), (![4, -116, -81, 1], 0), (![8, -84, -81, 1], 0),
          (![16, -98, -82, 2], 0), (![0, -112, -82, 2], 0), (![21, -108, -81, 1], 0),
          (![9, -116, -81, 1], 0), (![2, -101, -83, 1], 0), (![0, -114, -82, 1], 0),
          (![33, -120, -57, 3], 0), (![1, -118, -81, 1], 0), (![8, -112, -82, 2], 0),
          (![0, -36, -36, 36], 0), (![2, -96, -83, 1], 0), (![7, -56, -77, 7], 0),
          (![4, -81, -81, 1], 0), (![20, -104, -82, 1], 0), (![7, -96, -83, 1], 0),
          (![15, -116, -81, 1], 0), (![8, -56, -76, 4], 0), (![12, -128, -62, 2], 0),
          (![12, -106, -83, 1], 0), (![28, -98, -81, 1], 0), (![7, -111, -83, 1], 0),
          (![22, -105, -82, 1], 0), (![12, -96, -83, 1], 0), (![21, -114, -81, 1], 0),
          (![6, -24, -66, 6], 0), (![0, -82, -82, 2], 0), (![29, -96, -81, 1], 0),
          (![0, -126, -75, 3], 0), (![7, -91, -83, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block032_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 32
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block033Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -105, -84, 1], 0), (![17, -106, -83, 1], 0), (![18, -122, -79, 1], 0),
          (![0, -108, -84, 2], 0), (![12, -116, -82, 2], 0), (![2, -116, -83, 1], 0),
          (![8, -78, -81, 1], 0), (![3, -110, -84, 1], 0), (![22, -55, -77, 11], 0),
          (![7, -116, -83, 1], 0), (![13, -70, -79, 1], 0), (![22, -88, -82, 2], 0),
          (![12, -96, -84, 4], 0), (![9, -108, -81, 9], 0), (![2, -68, -79, 1], 0),
          (![12, -108, -84, 1], 0), (![30, -87, -81, 3], 0), (![2, -86, -83, 1], 0),
          (![7, -68, -79, 1], 0), (![32, -96, -80, 8], 0), (![44, -88, -78, 2], 0),
          (![7, -86, -83, 1], 0), (![6, -124, -81, 1], 0), (![16, -107, -84, 1], 0),
          (![0, -105, -85, 1], 0), (![1, -106, -85, 1], 0), (![31, -88, -81, 1], 0),
          (![26, -88, -82, 2], 0), (![0, -116, -84, 2], 0), (![0, -110, -85, 1], 0),
          (![4, -110, -85, 1], 0), (![12, -51, -75, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block033_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 33
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block034Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -101, -85, 1], 0), (![0, -112, -85, 1], 0), (![12, -72, -81, 3], 0),
          (![8, -116, -84, 2], 0), (![2, -76, -82, 2], 0), (![1, -96, -85, 1], 0),
          (![17, -68, -79, 1], 0), (![0, -37, -37, 37], 0), (![3, -73, -81, 1], 0),
          (![17, -86, -83, 1], 0), (![8, -96, -85, 1], 0), (![2, -60, -78, 2], 0),
          (![56, -64, -72, 8], 0), (![1, -116, -85, 1], 0), (![16, -106, -85, 1], 0),
          (![9, -95, -85, 1], 0), (![0, -117, -85, 1], 0), (![21, -120, -81, 3], 0),
          (![0, -92, -85, 1], 0), (![24, -96, -84, 4], 0), (![36, 0, -54, 6], 0),
          (![5, -92, -85, 1], 0), (![15, -126, -81, 1], 0), (![6, -109, -86, 1], 0),
          (![5, -111, -86, 1], 0), (![0, -44, -77, 11], 0), (![16, -96, -85, 1], 0),
          (![4, -112, -86, 2], 0), (![2, -126, -82, 2], 0), (![35, -112, -77, 7], 0),
          (![20, -110, -85, 1], 0), (![10, -111, -86, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block034_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 34
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block035Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -97, -85, 1], 0), (![2, -126, -83, 1], 0), (![9, -90, -85, 1], 0),
          (![12, -114, -84, 6], 0), (![0, -72, -82, 2], 0), (![9, -120, -85, 1], 0),
          (![42, -60, -75, 3], 0), (![11, -114, -86, 1], 0), (![13, -113, -86, 1], 0),
          (![42, -70, -77, 1], 0), (![5, -122, -85, 1], 0), (![4, -92, -86, 2], 0),
          (![24, -112, -84, 4], 0), (![24, -110, -85, 1], 0), (![5, -108, -87, 1], 0),
          (![0, -103, -87, 1], 0), (![28, -98, -84, 7], 0), (![2, -102, -87, 1], 0),
          (![35, -64, -77, 1], 0), (![4, -76, -84, 4], 0), (![22, -60, -78, 2], 0),
          (![3, -96, -87, 3], 0), (![10, -104, -87, 1], 0), (![0, -99, -87, 1], 0),
          (![9, -111, -87, 3], 0), (![7, -100, -87, 1], 0), (![9, -114, -87, 1], 0),
          (![14, -92, -86, 2], 0), (![14, -124, -84, 2], 0), (![52, -26, -65, 13], 0),
          (![0, -118, -87, 1], 0), (![10, -121, -86, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block035_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 35
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block036Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -123, -86, 1], 0), (![31, 62, -31, 31], 0), (![10, -98, -87, 1], 0),
          (![0, -38, -38, 38], 0), (![16, -128, -82, 2], 0), (![26, -116, -85, 1], 0),
          (![2, -120, -87, 1], 0), (![6, -117, -87, 3], 0), (![7, -95, -87, 1], 0),
          (![17, -102, -87, 1], 0), (![3, -90, -87, 3], 0), (![24, -112, -86, 2], 0),
          (![0, -112, -88, 4], 0), (![15, -98, -87, 1], 0), (![31, -74, -81, 1], 0),
          (![5, -93, -87, 1], 0), (![12, -95, -87, 1], 0), (![10, -94, -87, 1], 0),
          (![12, -120, -87, 1], 0), (![4, -72, -84, 4], 0), (![0, -132, -82, 2], 0),
          (![20, -114, -87, 1], 0), (![16, -126, -85, 1], 0), (![28, -122, -84, 1], 0),
          (![20, -99, -87, 1], 0), (![9, -120, -87, 3], 0), (![4, -124, -87, 1], 0),
          (![24, -92, -86, 2], 0), (![18, -120, -84, 6], 0), (![19, -118, -87, 1], 0),
          (![17, -120, -87, 1], 0), (![2, -125, -87, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block036_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 36
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block037Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -119, -87, 1], 0), (![1, -110, -89, 1], 0), (![3, -112, -89, 1], 0),
          (![6, -120, -88, 2], 0), (![46, -120, -78, 2], 0), (![6, -112, -89, 1], 0),
          (![2, -104, -89, 1], 0), (![7, -113, -89, 1], 0), (![2, -103, -89, 1], 0),
          (![4, -88, -87, 1], 0), (![1, -102, -89, 1], 0), (![60, -36, -66, 6], 0),
          (![40, -104, -84, 4], 0), (![27, -102, -87, 1], 0), (![0, -126, -63, 9], 0),
          (![2, -119, -89, 1], 0), (![13, -107, -89, 1], 0), (![3, -100, -89, 1], 0),
          (![3, -120, -89, 1], 0), (![8, -112, -88, 8], 0), (![22, -68, -82, 2], 0),
          (![6, -120, -89, 1], 0), (![16, -110, -89, 1], 0), (![12, -127, -87, 1], 0),
          (![5, -131, -86, 1], 0), (![1, -122, -89, 1], 0), (![11, -100, -89, 1], 0),
          (![2, -112, -90, 2], 0), (![0, -114, -90, 2], 0), (![9, -126, -87, 3], 0),
          (![8, -122, -89, 1], 0), (![0, -126, -84, 7], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block037_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 37
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block038Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -39, -39, 39], 0), (![7, -136, -83, 1], 0), (![0, -84, -87, 1], 0),
          (![2, -102, -90, 2], 0), (![8, -104, -90, 2], 0), (![5, -84, -87, 1], 0),
          (![21, -112, -89, 1], 0), (![10, -115, -90, 1], 0), (![0, -120, -90, 1], 0),
          (![2, -94, -89, 1], 0), (![24, -80, -85, 1], 0), (![0, -120, -90, 2], 0),
          (![32, 64, -32, 32], 0), (![7, -94, -89, 1], 0), (![16, -122, -89, 1], 0),
          (![0, -108, -90, 9], 0), (![4, -122, -90, 1], 0), (![35, -108, -87, 1], 0),
          (![0, 84, -21, 21], 0), (![48, -56, -76, 4], 0), (![10, -120, -90, 2], 0),
          (![12, -94, -89, 1], 0), (![2, -128, -89, 1], 0), (![0, -111, -91, 1], 0),
          (![1, -109, -91, 1], 0), (![0, -116, -91, 1], 0), (![3, -108, -91, 1], 0),
          (![0, -124, -90, 2], 0), (![20, -110, -90, 2], 0), (![0, -106, -91, 1], 0),
          (![4, -106, -91, 1], 0), (![3, -119, -91, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block038_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 38
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block039Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -126, -90, 1], 0), (![45, -72, -81, 3], 0), (![3, -104, -91, 1], 0),
          (![32, -114, -88, 2], 0), (![0, -120, -90, 6], 0), (![6, -104, -91, 1], 0),
          (![11, -118, -91, 1], 0), (![13, -109, -91, 1], 0), (![11, -119, -91, 1], 0),
          (![16, -92, -89, 1], 0), (![13, -118, -91, 1], 0), (![2, -92, -90, 2], 0),
          (![32, -72, -84, 4], 0), (![1, -124, -91, 1], 0), (![17, -128, -89, 1], 0),
          (![8, -123, -91, 1], 0), (![20, -122, -90, 1], 0), (![3, -132, -89, 1], 0),
          (![8, -124, -91, 1], 0), (![24, -60, -84, 12], 0), (![26, -112, -90, 2], 0),
          (![0, -126, -91, 1], 0), (![39, -96, -87, 3], 0), (![0, -119, -92, 1], 0),
          (![4, -119, -92, 1], 0), (![12, -88, -89, 1], 0), (![6, -98, -91, 1], 0),
          (![4, -72, -86, 2], 0), (![0, -130, -90, 2], 0), (![8, -98, -91, 1], 0),
          (![1, -128, -91, 1], 0), (![12, -115, -92, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block039_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 39
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block040Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -123, -92, 1], 0), (![0, -96, -91, 1], 0), (![4, -96, -91, 1], 0),
          (![12, -118, -92, 2], 0), (![56, -88, -82, 2], 0), (![12, -54, -81, 3], 0),
          (![21, -104, -91, 1], 0), (![6, -129, -91, 1], 0), (![30, -111, -90, 3], 0),
          (![11, -128, -91, 1], 0), (![9, -138, -87, 1], 0), (![2, -132, -90, 2], 0),
          (![36, -116, -88, 4], 0), (![3, -94, -91, 1], 0), (![2, -116, -93, 1], 0),
          (![0, -131, -91, 1], 0), (![2, -111, -93, 1], 0), (![25, -106, -91, 1], 0),
          (![7, -116, -93, 1], 0), (![24, -40, -76, 4], 0), (![22, -92, -90, 2], 0),
          (![21, -132, -89, 1], 0), (![11, -94, -91, 1], 0), (![9, -117, -93, 3], 0),
          (![7, -121, -93, 1], 0), (![23, -124, -91, 1], 0), (![33, 66, -33, 33], 0),
          (![2, -56, -82, 2], 0), (![6, -128, -92, 2], 0), (![28, -118, -91, 1], 0),
          (![7, -106, -93, 1], 0), (![19, -123, -92, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block040_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 40
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block041Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -121, -93, 1], 0), (![35, -42, -77, 7], 0), (![2, -126, -93, 1], 0),
          (![20, -122, -92, 2], 0), (![26, -92, -90, 2], 0), (![24, -126, -91, 1], 0),
          (![7, -126, -93, 1], 0), (![15, -128, -92, 1], 0), (![17, -111, -93, 1], 0),
          (![18, -114, -93, 3], 0), (![23, -128, -91, 1], 0), (![10, -84, -90, 2], 0),
          (![0, -48, -84, 12], 0), (![11, -134, -91, 1], 0), (![12, -126, -93, 1], 0),
          (![7, -118, -94, 1], 0), (![3, -122, -94, 1], 0), (![0, -136, -91, 1], 0),
          (![17, -106, -93, 1], 0), (![0, -32, -80, 16], 0), (![56, -28, -70, 14], 0),
          (![1, -88, -91, 1], 0), (![22, -116, -93, 1], 0), (![1, -125, -94, 1], 0),
          (![7, -124, -94, 1], 0), (![8, -140, -89, 1], 0), (![17, -126, -93, 1], 0),
          (![0, -132, -90, 6], 0), (![0, -126, -94, 2], 0), (![13, -80, -89, 1], 0),
          (![24, -114, -93, 3], 0), (![24, -131, -91, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block041_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 41
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block042Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -41, -41, 41], 0), (![1, -138, -91, 1], 0), (![22, -106, -93, 1], 0),
          (![8, -126, -94, 2], 0), (![0, -128, -94, 2], 0), (![0, -86, -91, 1], 0),
          (![1, -116, -95, 1], 0), (![0, -115, -95, 1], 0), (![1, -121, -95, 1], 0),
          (![4, -120, -95, 1], 0), (![0, -112, -95, 1], 0), (![0, 88, -22, 22], 0),
          (![8, -64, -88, 8], 0), (![3, -132, -93, 3], 0), (![0, -110, -95, 1], 0),
          (![10, -117, -95, 1], 0), (![36, -108, -90, 9], 0), (![5, -110, -95, 1], 0),
          (![1, -126, -95, 1], 0), (![12, -56, -84, 4], 0), (![8, -140, -90, 2], 0),
          (![13, -116, -95, 1], 0), (![2, -136, -93, 1], 0), (![0, -107, -95, 1], 0),
          (![4, -107, -95, 1], 0), (![38, -130, -89, 1], 0), (![1, -106, -95, 1], 0),
          (![14, -100, -94, 2], 0), (![10, -98, -94, 2], 0), (![11, -126, -95, 1], 0),
          (![17, -96, -93, 1], 0), (![0, -117, -96, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block042_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 42
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block043Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -105, -95, 1], 0), (![13, -126, -95, 1], 0), (![60, -72, -81, 3], 0),
          (![16, -136, -92, 2], 0), (![8, -96, -94, 2], 0), (![11, -106, -95, 1], 0),
          (![20, -86, -91, 1], 0), (![3, -123, -96, 1], 0), (![3, -124, -96, 1], 0),
          (![0, -132, -95, 1], 0), (![4, -132, -95, 1], 0), (![34, 68, -34, 34], 0),
          (![40, -64, -84, 4], 0), (![4, -102, -95, 1], 0), (![17, -136, -93, 1], 0),
          (![11, -131, -95, 1], 0), (![11, -123, -96, 1], 0), (![63, -72, -81, 9], 0),
          (![9, -102, -95, 1], 0), (![12, -120, -96, 4], 0), (![24, -132, -90, 6], 0),
          (![24, -86, -91, 1], 0), (![32, -126, -93, 1], 0), (![8, -128, -96, 1], 0),
          (![16, -119, -96, 1], 0), (![3, -144, -91, 1], 0), (![24, -112, -95, 1], 0),
          (![10, -136, -94, 2], 0), (![14, -94, -94, 2], 0), (![9, -100, -95, 1], 0),
          (![1, -136, -95, 1], 0), (![11, -129, -96, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block043_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 43
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block044Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![26, -121, -95, 1], 0), (![2, -122, -97, 1], 0), (![0, -124, -97, 1], 0),
          (![0, -42, -42, 42], 0), (![74, -76, -78, 2], 0), (![0, -114, -97, 1], 0),
          (![3, -84, -93, 3], 0), (![0, -113, -97, 1], 0), (![2, -127, -97, 1], 0),
          (![10, -118, -97, 1], 0), (![0, -128, -97, 1], 0), (![48, -120, -90, 2], 0),
          (![12, -128, -96, 4], 0), (![5, -128, -97, 1], 0), (![1, -96, -95, 1], 0),
          (![4, -129, -97, 1], 0), (![12, -125, -97, 1], 0), (![2, -130, -97, 1], 0),
          (![26, -106, -95, 1], 0), (![64, -112, -84, 4], 0), (![20, -136, -94, 2], 0),
          (![66, -120, -81, 3], 0), (![7, -28, -77, 7], 0), (![4, -95, -95, 1], 0),
          (![12, -132, -96, 3], 0), (![17, -122, -97, 1], 0), (![4, -140, -95, 1], 0),
          (![2, -120, -98, 2], 0), (![4, -118, -98, 2], 0), (![9, -108, -97, 1], 0),
          (![10, -108, -97, 1], 0), (![16, -134, -96, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block044_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 44
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block045Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![15, -129, -97, 1], 0), (![19, -124, -97, 1], 0), (![5, -134, -97, 1], 0),
          (![4, -126, -98, 2], 0), (![0, -152, -82, 2], 0), (![50, -116, -91, 1], 0),
          (![14, -108, -97, 1], 0), (![39, -99, -93, 3], 0), (![20, -113, -97, 1], 0),
          (![4, -104, -97, 1], 0), (![33, -132, -93, 3], 0), (![12, -124, -98, 2], 0),
          (![28, -32, -76, 4], 0), (![2, -152, -87, 1], 0), (![9, -104, -97, 1], 0),
          (![5, -103, -97, 1], 0), (![19, -109, -97, 1], 0), (![14, -134, -97, 1], 0),
          (![2, -102, -97, 1], 0), (![40, -128, -88, 8], 0), (![16, -124, -98, 2], 0),
          (![0, -138, -97, 1], 0), (![4, -138, -97, 1], 0), (![24, -113, -97, 1], 0),
          (![25, -137, -95, 1], 0), (![9, -144, -93, 3], 0), (![1, -122, -99, 1], 0),
          (![20, -88, -94, 2], 0), (![24, -126, -96, 6], 0), (![27, -122, -97, 1], 0),
          (![6, -120, -99, 1], 0), (![1, -117, -99, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block045_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 45
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block046Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -119, -99, 1], 0), (![8, -120, -99, 1], 0), (![7, -100, -97, 1], 0),
          (![16, -130, -98, 2], 0), (![6, -104, -98, 2], 0), (![3, -130, -99, 1], 0),
          (![19, -142, -95, 1], 0), (![0, -43, -43, 43], 0), (![2, -113, -99, 1], 0),
          (![0, 92, -23, 23], 0), (![3, -132, -99, 1], 0), (![18, -144, -66, 6], 0),
          (![32, -112, -96, 8], 0), (![6, -132, -99, 1], 0), (![6, -108, -99, 3], 0),
          (![26, -65, -91, 13], 0), (![8, -144, -96, 1], 0), (![2, -134, -99, 1], 0),
          (![1, -110, -99, 1], 0), (![0, -120, -100, 4], 0), (![26, -120, -98, 2], 0),
          (![7, -134, -99, 1], 0), (![18, -120, -99, 1], 0), (![2, -109, -99, 1], 0),
          (![0, -125, -100, 1], 0), (![13, -146, -95, 1], 0), (![22, -102, -97, 1], 0),
          (![6, -100, -98, 2], 0), (![8, -124, -100, 2], 0), (![48, -102, -93, 3], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block046_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code 46
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Witnesses :
    Fin 47 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block010Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block011Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block012Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block013Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block014Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block015Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block016Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block017Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block018Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block019Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block020Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block021Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block022Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block023Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block024Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block025Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block026Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block027Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block028Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block029Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block030Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block031Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block032Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block033Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block034Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block035Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block036Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block037Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block038Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block039Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block040Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block041Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block042Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block043Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block044Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block045Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block046Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative088_checked :
    ∀ b : Fin 47,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block010_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block011_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block012_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block013_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block014_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block015_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block016_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block017_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block018_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block019_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block020_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block021_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block022_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block023_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block024_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block025_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block026_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block027_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block028_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block029_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block030_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block031_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block032_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block033_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block034_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block035_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block036_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block037_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block038_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block039_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block040_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block041_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block042_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block043_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block044_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block045_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Block046_checked

/-- The checked finite certificate for representative 088. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative088 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative088_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative088Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative088_checked

/-- Escalation code for representative 089. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 2, 23)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative089_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 089. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -1, -2, 1], 0), (![2, -1, -1, 1], 0), (![1, -5, -3, 1], 0),
          (![0, -2, -4, 2], 0), (![4, -2, -2, 2], 0), (![4, -5, -5, 1], 0),
          (![3, -1, -5, 1], 0), (![0, -3, -6, 3], 0), (![1, -4, -7, 1], 0),
          (![0, -11, -7, 1], 0), (![6, -3, -3, 3], 0), (![2, -10, -6, 2], 0),
          (![0, -4, -8, 4], 0), (![0, -13, -9, 1], 0), (![4, -13, -9, 1], 0),
          (![3, -11, -10, 1], 0), (![0, -15, -10, 1], 0), (![7, -7, -9, 1], 0),
          (![0, -3, -9, 1], 0), (![8, -4, -4, 4], 0), (![8, -10, -10, 2], 0),
          (![5, -3, -9, 1], 0), (![11, -13, -7, 1], 0), (![4, -16, -12, 1], 0),
          (![2, -14, -13, 1], 0), (![3, -15, -9, 3], 0), (![4, -19, -9, 1], 0),
          (![6, -2, -10, 2], 0), (![0, -6, -12, 6], 0), (![7, -13, -13, 1], 0),
          (![8, -17, -13, 1], 0), (![2, -20, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 089. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -16, -15, 1], 0), (![0, -15, -15, 1], 0), (![1, -21, -15, 1], 0),
          (![2, -8, -14, 2], 0), (![0, -22, -14, 2], 0), (![6, -7, -13, 1], 0),
          (![1, -11, -15, 1], 0), (![0, -7, -14, 7], 0), (![0, -10, -15, 1], 0),
          (![10, -17, -15, 1], 0), (![3, -19, -17, 1], 0), (![12, -6, -6, 6], 0),
          (![4, -20, -12, 4], 0), (![6, -19, -17, 1], 0), (![12, -15, -15, 3], 0),
          (![1, -22, -18, 1], 0), (![2, -24, -18, 1], 0), (![1, -13, -17, 1], 0),
          (![10, -21, -17, 1], 0), (![0, -8, -16, 8], 0), (![0, -26, -18, 2], 0),
          (![13, -11, -15, 1], 0), (![5, -23, -19, 1], 0), (![0, -18, -19, 1], 0),
          (![4, -18, -19, 1], 0), (![2, -17, -19, 1], 0), (![14, -7, -7, 7], 0),
          (![8, -26, -18, 2], 0), (![6, -22, -20, 2], 0), (![9, -3, -15, 3], 0),
          (![10, -19, -19, 1], 0), (![0, -14, -19, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 089. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -9, -18, 9], 0), (![7, -15, -19, 1], 0), (![2, -21, -21, 1], 0),
          (![0, -30, -20, 2], 0), (![14, -14, -18, 2], 0), (![12, -17, -19, 1], 0),
          (![2, -31, -21, 1], 0), (![1, -28, -22, 1], 0), (![3, -29, -22, 1], 0),
          (![5, -33, -19, 1], 0), (![7, -31, -21, 1], 0), (![0, -6, -18, 2], 0),
          (![16, -8, -8, 8], 0), (![1, -27, -23, 1], 0), (![3, -25, -23, 1], 0),
          (![3, -12, -21, 3], 0), (![1, -32, -23, 1], 0), (![6, -25, -23, 1], 0),
          (![0, -33, -21, 3], 0), (![16, -20, -20, 4], 0), (![10, -6, -18, 2], 0),
          (![15, -13, -19, 1], 0), (![1, -35, -23, 1], 0), (![0, -33, -24, 1], 0),
          (![0, -34, -24, 1], 0), (![10, -9, -19, 1], 0), (![17, -21, -21, 1], 0),
          (![22, -26, -14, 2], 0), (![8, -32, -24, 2], 0), (![3, -37, -23, 1], 0),
          (![0, -25, -25, 1], 0), (![7, -35, -24, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 089. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -11, -22, 11], 0), (![18, -9, -9, 9], 0), (![16, -27, -23, 1], 0),
          (![4, -28, -26, 2], 0), (![6, -30, -18, 6], 0), (![4, -37, -25, 1], 0),
          (![9, -35, -25, 1], 0), (![2, -36, -26, 1], 0), (![19, -31, -22, 1], 0),
          (![18, -25, -23, 1], 0), (![0, -31, -27, 1], 0), (![8, -38, -18, 2], 0),
          (![12, -4, -20, 4], 0), (![3, -29, -27, 1], 0), (![7, -41, -21, 1], 0),
          (![5, -36, -27, 1], 0), (![0, -26, -27, 1], 0), (![16, -31, -25, 1], 0),
          (![3, -39, -27, 1], 0), (![0, -12, -24, 12], 0), (![14, -26, -26, 2], 0),
          (![6, -39, -27, 1], 0), (![0, -39, -27, 3], 0), (![7, -34, -28, 1], 0),
          (![8, -35, -28, 1], 0), (![3, -23, -27, 1], 0), (![13, -29, -27, 1], 0),
          (![16, -34, -26, 2], 0), (![4, -40, -28, 2], 0), (![4, -33, -29, 1], 0),
          (![0, -21, -27, 1], 0), (![2, -30, -29, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 089. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -32, -29, 1], 0), (![5, -21, -27, 1], 0), (![5, -29, -29, 1], 0),
          (![2, -32, -30, 2], 0), (![0, -30, -30, 2], 0), (![12, -39, -27, 3], 0),
          (![10, -39, -29, 1], 0), (![0, -13, -26, 13], 0), (![9, -33, -30, 3], 0),
          (![7, -35, -21, 7], 0), (![2, -25, -29, 1], 0), (![2, -42, -30, 2], 0),
          (![4, -16, -28, 4], 0), (![9, -43, -29, 1], 0), (![7, -25, -29, 1], 0),
          (![10, -40, -30, 1], 0), (![0, -45, -30, 1], 0), (![22, -11, -11, 11], 0),
          (![4, -23, -29, 1], 0), (![0, -44, -28, 4], 0), (![12, -14, -26, 2], 0),
          (![13, -19, -27, 1], 0), (![12, -25, -29, 1], 0), (![0, -45, -30, 3], 0),
          (![4, -41, -32, 1], 0), (![15, -43, -29, 1], 0), (![21, -21, -27, 3], 0),
          (![2, -22, -30, 2], 0), (![0, -14, -28, 14], 0), (![4, -49, -29, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 089. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Witnesses :
    Fin 5 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block004Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative089_checked :
    ∀ b : Fin 5,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Block004_checked

/-- The checked finite certificate for representative 089. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative089 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative089_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative089Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative089_checked

/-- Escalation code for representative 090. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 2, 24)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative090_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 090. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -2, -2, 1], 0), (![0, -2, -3, 1], 0), (![4, -2, -3, 1], 0),
          (![0, -4, -4, 2], 0), (![0, -4, -6, 2], 0), (![0, 8, 1, 1], 0),
          (![1, -6, -7, 1], 0), (![0, -6, -6, 3], 0), (![0, -10, -8, 1], 0),
          (![4, -10, -7, 1], 0), (![0, -6, -9, 3], 0), (![8, -4, -6, 2], 0),
          (![0, -8, -8, 4], 0), (![1, -6, -9, 1], 0), (![0, 0, -7, 1], 0),
          (![4, -12, -10, 1], 0), (![1, -11, -11, 1], 0), (![0, -10, -11, 1], 0),
          (![1, -16, -11, 1], 0), (![0, -8, -12, 4], 0), (![0, 16, 2, 2], 0),
          (![13, -6, -7, 1], 0), (![1, -6, -11, 1], 0), (![0, -15, -13, 1], 0),
          (![4, -15, -13, 1], 0), (![12, -6, -9, 3], 0), (![0, -10, -13, 1], 0),
          (![2, -12, -14, 2], 0), (![0, -12, -12, 6], 0), (![4, -20, -13, 1], 0),
          (![15, -12, -9, 1], 0), (![0, -17, -15, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 090. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -17, -15, 1], 0), (![4, -22, -13, 1], 0), (![0, -22, -15, 1], 0),
          (![0, -20, -16, 2], 0), (![8, -20, -14, 2], 0), (![4, -12, -15, 1], 0),
          (![6, -6, -13, 1], 0), (![0, -14, -14, 7], 0), (![1, -21, -17, 1], 0),
          (![0, -22, -17, 1], 0), (![1, -16, -17, 1], 0), (![0, -12, -18, 6], 0),
          (![16, -8, -12, 4], 0), (![16, -16, -13, 1], 0), (![0, 24, 3, 3], 0),
          (![4, -22, -18, 1], 0), (![6, -21, -18, 1], 0), (![10, -20, -17, 1], 0),
          (![0, -22, -19, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 090. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Witnesses :
    Fin 2 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block001Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative090_checked :
    ∀ b : Fin 2,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Block001_checked

/-- The checked finite certificate for representative 090. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative090 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative090_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative090Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative090_checked

/-- Escalation code for representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 2, 25)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -2, -2, 1], 0), (![0, -1, -3, 1], 0), (![0, -5, -5, 1], 0),
          (![2, -4, -4, 2], 0), (![0, -2, -6, 2], 0), (![1, -1, -5, 1], 0),
          (![1, -5, -7, 1], 0), (![3, -6, -6, 3], 0), (![0, -11, -8, 1], 0),
          (![2, -3, -7, 1], 0), (![0, -3, -9, 3], 0), (![0, -10, -10, 2], 0),
          (![4, -8, -8, 4], 0), (![7, -3, -7, 1], 0), (![7, -11, -9, 1], 0),
          (![0, -15, -10, 1], 0), (![2, -10, -11, 1], 0), (![0, -9, -11, 1], 0),
          (![4, -9, -11, 1], 0), (![0, -4, -12, 4], 0), (![2, -2, -10, 2], 0),
          (![7, -15, -11, 1], 0), (![1, -13, -13, 1], 0), (![3, -14, -13, 1], 0),
          (![3, -18, -13, 1], 0), (![0, -15, -15, 3], 0), (![5, -11, -13, 1], 0),
          (![2, -10, -14, 2], 0), (![6, -12, -12, 6], 0), (![0, -3, -11, 1], 0),
          (![0, -15, -15, 1], 0), (![0, -20, -15, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -20, -15, 1], 0), (![3, -21, -15, 1], 0), (![15, -13, -11, 1], 0),
          (![0, -22, -16, 2], 0), (![4, -6, -14, 2], 0), (![3, -11, -15, 1], 0),
          (![10, -17, -15, 1], 0), (![7, -14, -14, 7], 0), (![3, -22, -17, 1], 0),
          (![2, -23, -17, 1], 0), (![1, -15, -17, 1], 0), (![0, -6, -18, 6], 0),
          (![0, -20, -20, 4], 0), (![7, -23, -17, 1], 0), (![3, -3, -15, 3], 0),
          (![12, -20, -16, 1], 0), (![6, -24, -18, 1], 0), (![8, -25, -17, 1], 0),
          (![6, -27, -17, 1], 0), (![8, -16, -16, 8], 0), (![14, -6, -14, 2], 0),
          (![2, -29, -17, 1], 0), (![13, -17, -17, 1], 0), (![0, -25, -20, 1], 0),
          (![0, -27, -20, 1], 0), (![7, -29, -17, 1], 0), (![0, -7, -21, 7], 0),
          (![14, -22, -18, 2], 0), (![0, -30, -20, 2], 0), (![3, -15, -21, 3], 0),
          (![4, -23, -21, 1], 0), (![5, -24, -21, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -18, -18, 9], 0), (![4, -29, -21, 1], 0), (![5, -31, -13, 1], 0),
          (![4, -20, -22, 2], 0), (![0, -18, -22, 2], 0), (![16, -27, -17, 1], 0),
          (![2, -17, -21, 1], 0), (![10, -28, -21, 1], 0), (![1, -32, -22, 1], 0),
          (![4, -33, -21, 1], 0), (![3, -29, -23, 1], 0), (![8, -18, -22, 2], 0),
          (![0, -8, -24, 8], 0), (![3, -23, -23, 1], 0), (![1, -33, -23, 1], 0),
          (![0, -33, -24, 3], 0), (![1, -34, -23, 1], 0), (![4, -21, -23, 1], 0),
          (![6, -9, -21, 3], 0), (![4, -4, -20, 4], 0), (![14, -30, -22, 2], 0),
          (![3, -19, -23, 1], 0), (![9, -21, -23, 1], 0), (![0, -30, -25, 1], 0),
          (![4, -30, -25, 1], 0), (![11, -33, -23, 1], 0), (![0, -25, -25, 1], 0),
          (![2, -26, -26, 2], 0), (![6, -28, -26, 2], 0), (![4, -35, -25, 1], 0),
          (![11, -19, -23, 1], 0), (![0, -33, -26, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -22, -22, 11], 0), (![0, -9, -27, 9], 0), (![9, -35, -25, 1], 0),
          (![6, -36, -26, 2], 0), (![0, -30, -30, 6], 0), (![8, -39, -23, 1], 0),
          (![2, -33, -27, 1], 0), (![1, -30, -27, 1], 0), (![0, -39, -26, 1], 0),
          (![8, -21, -25, 1], 0), (![1, -27, -27, 1], 0), (![10, -22, -26, 2], 0),
          (![4, -20, -28, 4], 0), (![6, -37, -27, 1], 0), (![1, -25, -27, 1], 0),
          (![0, -36, -28, 1], 0), (![4, -36, -28, 1], 0), (![0, -17, -25, 1], 0),
          (![12, -33, -27, 1], 0), (![12, -24, -24, 12], 0), (![0, -6, -22, 2], 0),
          (![11, -27, -27, 1], 0), (![21, -9, -21, 3], 0), (![2, -36, -29, 1], 0),
          (![4, -41, -28, 1], 0), (![2, -31, -29, 1], 0), (![9, -11, -23, 1], 0),
          (![0, -30, -30, 2], 0), (![0, -40, -30, 2], 0), (![2, -41, -29, 1], 0),
          (![17, -33, -27, 1], 0), (![0, -37, -30, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -37, -30, 1], 0), (![7, -41, -29, 1], 0), (![2, -19, -27, 1], 0),
          (![8, -40, -30, 2], 0), (![6, -42, -30, 2], 0), (![21, -33, -27, 3], 0),
          (![7, -19, -27, 1], 0), (![13, -26, -26, 13], 0), (![0, -45, -30, 3], 0),
          (![0, -35, -35, 7], 0), (![0, -33, -31, 1], 0), (![30, -26, -22, 2], 0),
          (![0, -44, -32, 4], 0), (![0, -43, -31, 1], 0), (![4, -43, -31, 1], 0),
          (![0, -44, -31, 1], 0), (![2, -30, -31, 1], 0), (![0, -11, -33, 11], 0),
          (![0, -29, -31, 1], 0), (![8, -12, -28, 4], 0), (![6, -22, -30, 2], 0),
          (![5, -29, -31, 1], 0), (![3, -15, -27, 1], 0), (![6, -30, -33, 3], 0),
          (![3, -45, -32, 1], 0), (![2, -27, -31, 1], 0), (![0, -27, -33, 3], 0),
          (![20, -34, -30, 2], 0), (![14, -28, -28, 14], 0), (![3, -43, -33, 1], 0),
          (![16, -47, -27, 1], 0), (![5, -36, -33, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -46, -33, 1], 0), (![17, -35, -31, 1], 0), (![3, -33, -33, 1], 0),
          (![6, -44, -34, 2], 0), (![4, -46, -34, 2], 0), (![6, -33, -33, 1], 0),
          (![0, -31, -33, 1], 0), (![3, -50, -32, 1], 0), (![2, -46, -34, 1], 0),
          (![12, -27, -33, 3], 0), (![13, -43, -33, 1], 0), (![2, -30, -34, 2], 0),
          (![0, -12, -36, 12], 0), (![1, -29, -33, 1], 0), (![1, -41, -35, 1], 0),
          (![0, -40, -35, 1], 0), (![1, -46, -35, 1], 0), (![4, -45, -35, 1], 0),
          (![0, -37, -35, 1], 0), (![0, -40, -40, 8], 0), (![14, -46, -34, 2], 0),
          (![5, -37, -35, 1], 0), (![0, -35, -35, 1], 0), (![10, -42, -35, 1], 0),
          (![0, -44, -36, 1], 0), (![5, -35, -35, 1], 0), (![1, -51, -35, 1], 0),
          (![6, -6, -30, 6], 0), (![24, -40, -32, 2], 0), (![13, -41, -35, 1], 0),
          (![21, -45, -33, 3], 0), (![4, -49, -36, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -32, -35, 1], 0), (![11, -53, -33, 1], 0), (![1, -31, -35, 1], 0),
          (![12, -48, -36, 2], 0), (![16, -50, -34, 2], 0), (![3, -47, -37, 1], 0),
          (![2, -49, -37, 1], 0), (![1, -40, -37, 1], 0), (![3, -50, -37, 1], 0),
          (![2, -39, -37, 1], 0), (![0, -13, -39, 13], 0), (![12, -54, -34, 2], 0),
          (![16, -32, -32, 16], 0), (![3, -39, -39, 3], 0), (![2, -53, -37, 1], 0),
          (![1, -48, -38, 1], 0), (![9, -42, -39, 3], 0), (![0, -57, -35, 1], 0),
          (![1, -35, -37, 1], 0), (![28, -12, -28, 4], 0), (![4, -58, -34, 2], 0),
          (![3, -55, -37, 1], 0), (![3, -59, -33, 1], 0), (![3, -53, -38, 1], 0),
          (![1, -54, -38, 1], 0), (![16, -45, -37, 1], 0), (![12, -53, -37, 1], 0),
          (![26, -34, -34, 2], 0), (![0, -50, -40, 2], 0), (![11, -35, -37, 1], 0),
          (![6, -57, -37, 1], 0), (![9, -54, -39, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -56, -38, 1], 0), (![8, -57, -37, 1], 0), (![0, -45, -45, 9], 0),
          (![0, -54, -40, 2], 0), (![14, -58, -34, 2], 0), (![9, -25, -35, 1], 0),
          (![17, -53, -37, 1], 0), (![17, -34, -34, 17], 0), (![4, -52, -40, 1], 0),
          (![21, -47, -37, 1], 0), (![25, -35, -35, 1], 0), (![0, -14, -42, 14], 0),
          (![28, -44, -36, 4], 0), (![9, -13, -31, 1], 0), (![22, -49, -37, 1], 0),
          (![3, -56, -40, 1], 0), (![0, -57, -40, 1], 0), (![15, -33, -39, 3], 0),
          (![0, -53, -41, 1], 0), (![0, -60, -40, 4], 0), (![6, -30, -42, 6], 0),
          (![2, -45, -41, 1], 0), (![7, -47, -41, 1], 0), (![13, -60, -37, 1], 0),
          (![5, -44, -41, 1], 0), (![7, -45, -41, 1], 0), (![5, -43, -41, 1], 0),
          (![8, -46, -42, 2], 0), (![10, -48, -42, 2], 0), (![7, -63, -37, 1], 0),
          (![7, -7, -35, 7], 0), (![2, -54, -42, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -55, -42, 1], 0), (![5, -59, -41, 1], 0), (![3, -25, -37, 1], 0),
          (![18, -36, -36, 18], 0), (![8, -58, -42, 2], 0), (![4, -39, -41, 1], 0),
          (![0, -9, -33, 3], 0), (![0, -38, -41, 1], 0), (![8, -57, -42, 1], 0),
          (![14, -43, -41, 1], 0), (![3, -53, -43, 1], 0), (![10, -62, -26, 2], 0),
          (![8, -40, -44, 4], 0), (![6, -53, -43, 1], 0), (![6, -49, -43, 1], 0),
          (![1, -58, -43, 1], 0), (![1, -62, -42, 1], 0), (![1, -59, -43, 1], 0),
          (![10, -51, -43, 1], 0), (![0, -36, -44, 4], 0), (![32, -54, -34, 2], 0),
          (![0, -45, -45, 3], 0), (![8, -59, -43, 1], 0), (![9, -46, -43, 1], 0),
          (![0, -60, -45, 3], 0), (![10, -67, -35, 1], 0), (![6, -43, -43, 1], 0),
          (![4, -34, -42, 2], 0), (![20, -56, -42, 2], 0), (![3, -63, -43, 1], 0),
          (![10, -61, -43, 1], 0), (![11, -44, -43, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -38, -38, 19], 0), (![16, -49, -43, 1], 0), (![12, -65, -41, 1], 0),
          (![2, -64, -44, 2], 0), (![8, -66, -42, 2], 0), (![4, -55, -45, 1], 0),
          (![3, -51, -45, 1], 0), (![12, -60, -45, 3], 0), (![4, -50, -45, 1], 0),
          (![6, -51, -45, 1], 0), (![9, -63, -45, 3], 0), (![6, -58, -46, 2], 0),
          (![16, -36, -44, 4], 0), (![0, -47, -45, 1], 0), (![4, -47, -45, 1], 0),
          (![9, -60, -45, 1], 0), (![3, -46, -45, 1], 0), (![15, -41, -43, 1], 0),
          (![0, -45, -45, 1], 0), (![0, -16, -48, 16], 0), (![6, -46, -46, 2], 0),
          (![5, -45, -45, 1], 0), (![5, -65, -45, 1], 0), (![2, -62, -46, 1], 0),
          (![0, -63, -46, 1], 0), (![45, -39, -33, 3], 0), (![38, -47, -37, 1], 0),
          (![2, -66, -46, 2], 0), (![0, -66, -48, 6], 0), (![4, -67, -45, 1], 0),
          (![1, -57, -47, 1], 0), (![2, -58, -47, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -54, -47, 1], 0), (![18, -51, -45, 1], 0), (![6, -55, -47, 1], 0),
          (![2, -68, -46, 2], 0), (![8, -42, -46, 2], 0), (![8, -55, -47, 1], 0),
          (![14, -29, -41, 1], 0), (![1, -50, -47, 1], 0), (![8, -52, -47, 1], 0),
          (![3, -65, -47, 1], 0), (![21, -51, -45, 1], 0), (![12, -18, -42, 6], 0),
          (![8, -8, -40, 8], 0), (![7, -35, -49, 7], 0), (![9, -33, -45, 3], 0),
          (![4, -61, -48, 1], 0), (![3, -63, -48, 1], 0), (![6, -67, -47, 1], 0),
          (![0, -55, -55, 11], 0), (![28, -60, -44, 4], 0), (![6, -38, -46, 2], 0),
          (![2, -69, -47, 1], 0), (![1, -45, -47, 1], 0), (![4, -66, -48, 1], 0),
          (![1, -70, -47, 1], 0), (![7, -69, -47, 1], 0), (![0, -17, -51, 17], 0),
          (![18, -42, -46, 2], 0), (![0, -60, -50, 2], 0), (![30, -51, -45, 3], 0),
          (![10, -37, -45, 1], 0), (![3, -69, -48, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block011Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![21, -42, -42, 21], 0), (![11, -45, -47, 1], 0), (![24, -45, -45, 1], 0),
          (![8, -60, -50, 2], 0), (![22, -66, -46, 2], 0), (![13, -45, -47, 1], 0),
          (![2, -73, -47, 1], 0), (![4, -71, -48, 1], 0), (![11, -69, -48, 1], 0),
          (![18, -67, -47, 1], 0), (![7, -73, -47, 1], 0), (![0, -50, -50, 2], 0),
          (![4, -52, -52, 4], 0), (![17, -69, -47, 1], 0), (![30, -57, -45, 1], 0),
          (![9, -66, -51, 3], 0), (![4, -67, -50, 1], 0), (![1, -75, -47, 1], 0),
          (![6, -69, -51, 3], 0), (![12, -56, -52, 4], 0), (![8, -70, -50, 2], 0),
          (![5, -77, -45, 1], 0), (![8, -75, -47, 1], 0), (![20, -66, -48, 1], 0),
          (![0, -64, -51, 1], 0), (![31, -61, -45, 1], 0), (![5, -63, -51, 1], 0),
          (![22, -38, -46, 2], 0), (![0, -66, -52, 2], 0), (![2, -57, -51, 1], 0),
          (![17, -73, -47, 1], 0), (![4, -68, -51, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block011_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 11
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block012Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![28, -60, -47, 1], 0), (![3, -45, -51, 3], 0), (![10, -59, -51, 1], 0),
          (![22, -44, -44, 22], 0), (![0, -18, -54, 18], 0), (![7, -55, -51, 1], 0),
          (![9, -69, -51, 1], 0), (![14, -70, -50, 1], 0), (![3, -65, -52, 1], 0),
          (![12, -57, -51, 1], 0), (![0, -73, -51, 1], 0), (![18, -70, -50, 2], 0),
          (![12, -72, -52, 4], 0), (![5, -73, -51, 1], 0), (![10, -53, -51, 1], 0),
          (![3, -70, -52, 1], 0), (![7, -69, -52, 1], 0), (![6, -35, -47, 1], 0),
          (![2, -75, -51, 1], 0), (![0, -60, -60, 12], 0), (![16, -78, -46, 2], 0),
          (![17, -57, -51, 1], 0), (![21, -69, -51, 3], 0), (![0, -66, -53, 1], 0),
          (![1, -68, -53, 1], 0), (![0, -61, -53, 1], 0), (![3, -69, -53, 1], 0),
          (![4, -66, -54, 2], 0), (![2, -60, -54, 2], 0), (![0, -71, -53, 1], 0),
          (![4, -71, -53, 1], 0), (![3, -58, -53, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block012_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 12
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block013Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![22, -62, -51, 1], 0), (![20, -69, -51, 1], 0), (![3, -73, -53, 1], 0),
          (![0, -78, -52, 2], 0), (![16, -42, -50, 2], 0), (![9, -9, -45, 9], 0),
          (![11, -59, -53, 1], 0), (![23, -46, -46, 23], 0), (![36, -60, -48, 3], 0),
          (![19, -73, -51, 1], 0), (![13, -59, -53, 1], 0), (![2, -54, -54, 2], 0),
          (![20, -44, -52, 4], 0), (![1, -53, -53, 1], 0), (![10, -21, -43, 1], 0),
          (![0, -77, -56, 7], 0), (![14, -78, -51, 1], 0), (![0, -19, -57, 19], 0),
          (![8, -53, -53, 1], 0), (![8, -40, -56, 8], 0), (![12, -74, -54, 2], 0),
          (![0, -51, -53, 1], 0), (![0, -67, -55, 1], 0), (![18, -72, -54, 3], 0),
          (![8, -78, -53, 1], 0), (![1, -71, -55, 1], 0), (![24, -75, -51, 3], 0),
          (![2, -50, -54, 2], 0), (![0, -72, -56, 2], 0), (![1, -61, -55, 1], 0),
          (![8, -71, -55, 1], 0), (![0, -60, -55, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block013_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 13
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block014Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -60, -55, 1], 0), (![0, -81, -53, 1], 0), (![14, -21, -49, 7], 0),
          (![8, -72, -56, 2], 0), (![0, -34, -50, 2], 0), (![29, -69, -51, 1], 0),
          (![21, -73, -53, 1], 0), (![0, -69, -56, 1], 0), (![4, -69, -56, 1], 0),
          (![18, -81, -51, 3], 0), (![15, -65, -55, 1], 0), (![24, -66, -54, 2], 0),
          (![24, -48, -48, 24], 0), (![9, -77, -55, 1], 0), (![0, -55, -55, 1], 0),
          (![7, -81, -54, 1], 0), (![0, -80, -55, 1], 0), (![5, -55, -55, 1], 0),
          (![16, -61, -55, 1], 0), (![0, -12, -44, 4], 0), (![22, -54, -54, 2], 0),
          (![1, -81, -55, 1], 0), (![14, -77, -55, 1], 0), (![4, -78, -56, 1], 0),
          (![1, -72, -57, 1], 0), (![0, -65, -65, 13], 0), (![8, -81, -55, 1], 0),
          (![42, -18, -42, 6], 0), (![4, -72, -58, 2], 0), (![3, -75, -57, 1], 0),
          (![6, -87, -51, 3], 0), (![7, -74, -57, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block014_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 14
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block015Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -80, -56, 1], 0), (![3, -77, -57, 1], 0), (![1, -43, -53, 1], 0),
          (![8, -82, -56, 2], 0), (![4, -62, -58, 2], 0), (![23, -71, -55, 1], 0),
          (![11, -75, -57, 1], 0), (![1, -60, -57, 1], 0), (![0, -71, -58, 1], 0),
          (![0, -85, -55, 1], 0), (![2, -59, -57, 1], 0), (![18, -22, -46, 2], 0),
          (![0, -60, -60, 4], 0), (![39, -51, -51, 3], 0), (![7, -59, -57, 1], 0),
          (![5, -76, -58, 1], 0), (![0, -75, -60, 3], 0), (![16, -65, -57, 1], 0),
          (![3, -57, -57, 1], 0), (![0, -80, -60, 4], 0), (![4, -82, -58, 2], 0),
          (![6, -57, -57, 1], 0), (![12, -59, -57, 1], 0), (![13, -80, -57, 1], 0),
          (![0, -81, -58, 1], 0), (![29, -43, -51, 1], 0), (![2, -71, -59, 1], 0),
          (![34, -66, -54, 2], 0), (![0, -74, -60, 2], 0), (![1, -85, -57, 1], 0),
          (![7, -71, -59, 1], 0), (![0, -81, -60, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block015_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 15
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block016Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -66, -59, 1], 0), (![21, -75, -57, 1], 0), (![21, -87, -51, 3], 0),
          (![8, -74, -60, 2], 0), (![14, -82, -58, 2], 0), (![2, -53, -57, 1], 0),
          (![2, -81, -59, 1], 0), (![6, -84, -58, 1], 0), (![12, -76, -59, 1], 0),
          (![7, -53, -57, 1], 0), (![7, -81, -59, 1], 0), (![4, -38, -54, 2], 0),
          (![16, -80, -60, 4], 0), (![8, -87, -57, 1], 0), (![2, -61, -59, 1], 0),
          (![4, -77, -60, 1], 0), (![17, -84, -57, 1], 0), (![0, -21, -63, 21], 0),
          (![7, -61, -59, 1], 0), (![12, -84, -60, 4], 0), (![42, -66, -54, 6], 0),
          (![34, -85, -45, 1], 0), (![21, -57, -57, 1], 0), (![0, -82, -60, 1], 0),
          (![4, -82, -60, 1], 0), (![15, -45, -55, 1], 0), (![12, -61, -59, 1], 0),
          (![14, -38, -54, 2], 0), (![26, -52, -52, 26], 0), (![2, -49, -57, 1], 0),
          (![2, -77, -61, 1], 0), (![0, -78, -61, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block016_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 16
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block017Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -78, -61, 1], 0), (![7, -49, -57, 1], 0), (![0, -69, -61, 1], 0),
          (![0, -90, -60, 6], 0), (![0, -70, -70, 14], 0), (![5, -69, -61, 1], 0),
          (![9, -45, -63, 9], 0), (![5, -68, -61, 1], 0), (![0, -87, -60, 1], 0),
          (![10, -79, -61, 1], 0), (![5, -83, -61, 1], 0), (![0, -66, -62, 2], 0),
          (![60, -52, -44, 4], 0), (![2, -65, -61, 1], 0), (![2, -85, -61, 1], 0),
          (![11, -86, -60, 1], 0), (![2, -78, -62, 1], 0), (![7, -65, -61, 1], 0),
          (![7, -85, -61, 1], 0), (![0, -88, -64, 8], 0), (![0, -86, -62, 2], 0),
          (![12, -69, -63, 3], 0), (![17, -77, -61, 1], 0), (![9, -64, -61, 1], 0),
          (![15, -72, -63, 3], 0), (![12, -65, -61, 1], 0), (![9, -63, -61, 1], 0),
          (![8, -86, -62, 2], 0), (![0, -88, -62, 2], 0), (![6, -45, -57, 1], 0),
          (![19, -79, -61, 1], 0), (![20, -74, -61, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block017_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 17
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block018Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![13, -80, -62, 1], 0), (![19, -69, -61, 1], 0), (![1, -79, -63, 1], 0),
          (![4, -60, -62, 2], 0), (![0, -22, -66, 22], 0), (![1, -73, -63, 1], 0),
          (![5, -81, -63, 1], 0), (![27, -54, -54, 27], 0), (![8, -87, -62, 1], 0),
          (![0, -37, -55, 1], 0), (![12, -87, -63, 3], 0), (![0, -58, -62, 2], 0),
          (![16, -24, -56, 8], 0), (![1, -69, -63, 1], 0), (![14, -89, -61, 1], 0),
          (![8, -84, -63, 1], 0), (![3, -68, -63, 1], 0), (![10, -71, -63, 1], 0),
          (![8, -69, -63, 1], 0), (![12, -44, -60, 4], 0), (![10, -58, -62, 2], 0),
          (![14, -81, -63, 1], 0), (![22, -85, -61, 1], 0), (![10, -86, -63, 1], 0),
          (![5, -66, -63, 1], 0), (![15, -93, -39, 3], 0), (![16, -73, -63, 1], 0),
          (![6, -30, -54, 2], 0), (![12, -60, -66, 6], 0), (![16, -83, -63, 1], 0),
          (![21, -45, -57, 1], 0), (![3, -64, -63, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block018_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 18
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block019Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -76, -63, 1], 0), (![2, -99, -57, 1], 0), (![1, -63, -63, 1], 0),
          (![6, -90, -64, 2], 0), (![4, -54, -62, 2], 0), (![7, -99, -57, 1], 0),
          (![13, -89, -63, 1], 0), (![14, -66, -63, 1], 0), (![0, -82, -65, 1], 0),
          (![0, -77, -65, 1], 0), (![4, -77, -65, 1], 0), (![0, -54, -66, 6], 0),
          (![40, -68, -60, 4], 0), (![4, -75, -65, 1], 0), (![48, -81, -51, 3], 0),
          (![3, -86, -65, 1], 0), (![10, -80, -65, 1], 0), (![13, -63, -63, 1], 0),
          (![5, -87, -65, 1], 0), (![28, -56, -56, 28], 0), (![6, -86, -66, 2], 0),
          (![11, -11, -55, 11], 0), (![13, -81, -65, 1], 0), (![0, -70, -65, 1], 0),
          (![0, -90, -65, 1], 0), (![10, -87, -65, 1], 0), (![0, -23, -69, 23], 0),
          (![32, -94, -54, 2], 0), (![10, -72, -66, 2], 0), (![6, -51, -63, 3], 0),
          (![11, -71, -65, 1], 0), (![5, -84, -66, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block019_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 19
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block020Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![30, -84, -63, 3], 0), (![14, -87, -65, 1], 0), (![13, -71, -65, 1], 0),
          (![0, -92, -66, 2], 0), (![34, -70, -62, 2], 0), (![18, -93, -63, 1], 0),
          (![49, -21, -49, 7], 0), (![4, -89, -66, 1], 0), (![2, -90, -66, 1], 0),
          (![9, -67, -65, 1], 0), (![0, -65, -65, 1], 0), (![6, -66, -66, 2], 0),
          (![12, -88, -68, 4], 0), (![0, -95, -65, 1], 0), (![4, -95, -65, 1], 0),
          (![3, -96, -66, 3], 0), (![3, -80, -67, 1], 0), (![2, -79, -67, 1], 0),
          (![12, -99, -63, 3], 0), (![8, -92, -68, 4], 0), (![12, -66, -66, 2], 0),
          (![7, -79, -67, 1], 0), (![2, -89, -67, 1], 0), (![19, -90, -65, 1], 0),
          (![1, -90, -67, 1], 0), (![8, -77, -67, 1], 0), (![6, -75, -67, 1], 0),
          (![0, -62, -66, 2], 0), (![6, -100, -64, 2], 0), (![2, -73, -67, 1], 0),
          (![13, -85, -67, 1], 0), (![3, -92, -67, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block020_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 20
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block021Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![29, -58, -58, 29], 0), (![9, -87, -69, 3], 0), (![12, -89, -67, 1], 0),
          (![4, -92, -68, 2], 0), (![24, -54, -66, 6], 0), (![10, -101, -63, 1], 0),
          (![33, -69, -63, 1], 0), (![3, -88, -68, 1], 0), (![3, -89, -68, 1], 0),
          (![1, -95, -67, 1], 0), (![11, -61, -65, 1], 0), (![26, -86, -66, 2], 0),
          (![4, -60, -68, 4], 0), (![16, -75, -67, 1], 0), (![8, -95, -67, 1], 0),
          (![0, -99, -66, 1], 0), (![11, -88, -68, 1], 0), (![3, -101, -65, 1], 0),
          (![3, -97, -67, 1], 0), (![0, -24, -72, 24], 0), (![2, -58, -66, 2], 0),
          (![3, -67, -67, 1], 0), (![9, -69, -69, 3], 0), (![8, -93, -68, 1], 0),
          (![16, -84, -68, 1], 0), (![22, -79, -67, 1], 0), (![0, -57, -65, 1], 0),
          (![2, -82, -70, 2], 0), (![0, -80, -70, 2], 0), (![5, -57, -65, 1], 0),
          (![1, -65, -67, 1], 0), (![11, -94, -68, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block021_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 21
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block022Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -105, -62, 1], 0), (![25, -95, -65, 1], 0), (![13, -67, -67, 1], 0),
          (![2, -92, -70, 2], 0), (![8, -90, -70, 2], 0), (![3, -99, -69, 3], 0),
          (![31, -59, -63, 1], 0), (![16, -93, -68, 1], 0), (![0, -99, -72, 9], 0),
          (![11, -65, -67, 1], 0), (![2, -63, -67, 1], 0), (![0, -74, -70, 2], 0),
          (![0, -80, -80, 16], 0), (![13, -65, -67, 1], 0), (![7, -63, -67, 1], 0),
          (![6, -86, -70, 1], 0), (![3, -91, -70, 1], 0), (![28, -85, -67, 1], 0),
          (![27, -89, -67, 1], 0), (![28, -92, -68, 4], 0), (![10, -74, -70, 2], 0),
          (![49, -77, -63, 7], 0), (![12, -63, -67, 1], 0), (![3, -102, -69, 3], 0),
          (![0, -95, -70, 1], 0), (![21, -67, -67, 1], 0), (![12, -63, -69, 3], 0),
          (![0, -70, -70, 2], 0), (![20, -84, -70, 2], 0), (![15, -55, -65, 1], 0),
          (![0, -107, -65, 1], 0), (![0, -97, -70, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block022_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 22
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block023Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -88, -71, 1], 0), (![0, -89, -71, 1], 0), (![4, -89, -71, 1], 0),
          (![0, -88, -72, 2], 0), (![10, -70, -70, 2], 0), (![4, -83, -71, 1], 0),
          (![31, -75, -67, 1], 0), (![18, -86, -70, 1], 0), (![0, -105, -70, 7], 0),
          (![18, -27, -63, 9], 0), (![2, -95, -71, 1], 0), (![2, -102, -70, 2], 0),
          (![12, -12, -60, 12], 0), (![4, -79, -71, 1], 0), (![7, -95, -71, 1], 0),
          (![9, -94, -71, 1], 0), (![5, -78, -71, 1], 0), (![1, -107, -67, 1], 0),
          (![9, -79, -71, 1], 0), (![48, -80, -64, 4], 0), (![26, -82, -70, 2], 0),
          (![1, -57, -67, 1], 0), (![0, -99, -71, 1], 0), (![3, -90, -72, 1], 0),
          (![3, -92, -72, 1], 0), (![2, -75, -71, 1], 0), (![8, -57, -67, 1], 0),
          (![42, -90, -66, 6], 0), (![8, -98, -72, 2], 0), (![7, -75, -71, 1], 0),
          (![9, -57, -69, 3], 0), (![7, -94, -72, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block023_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 23
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block024Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![31, -62, -62, 31], 0), (![0, -73, -71, 1], 0), (![4, -73, -71, 1], 0),
          (![8, -64, -70, 2], 0), (![22, -106, -66, 2], 0), (![12, -75, -71, 1], 0),
          (![3, -55, -67, 1], 0), (![8, -97, -72, 1], 0), (![7, -98, -72, 1], 0),
          (![22, -87, -71, 1], 0), (![5, -103, -71, 1], 0), (![2, -62, -70, 2], 0),
          (![24, -96, -72, 4], 0), (![27, -63, -69, 3], 0), (![6, -89, -73, 1], 0),
          (![3, -94, -73, 1], 0), (![0, -90, -75, 3], 0), (![8, -89, -73, 1], 0),
          (![1, -83, -73, 1], 0), (![32, -100, -68, 4], 0), (![6, -94, -74, 2], 0),
          (![19, -99, -71, 1], 0), (![38, -61, -65, 1], 0), (![3, -98, -73, 1], 0),
          (![9, -96, -73, 1], 0), (![1, -99, -73, 1], 0), (![9, -47, -65, 1], 0),
          (![4, -98, -74, 2], 0), (![2, -80, -74, 2], 0), (![11, -83, -73, 1], 0),
          (![3, -79, -73, 1], 0), (![12, -90, -75, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block024_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 24
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block025Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -98, -73, 1], 0), (![4, -101, -73, 1], 0), (![33, -99, -69, 3], 0),
          (![6, -100, -74, 2], 0), (![4, -78, -74, 2], 0), (![14, -41, -63, 1], 0),
          (![9, -101, -73, 1], 0), (![8, -78, -73, 1], 0), (![12, -104, -72, 1], 0),
          (![0, -85, -85, 17], 0), (![6, -103, -73, 1], 0), (![0, -26, -78, 26], 0),
          (![24, -108, -68, 4], 0), (![8, -103, -73, 1], 0), (![16, -99, -73, 1], 0),
          (![6, -104, -73, 1], 0), (![9, -76, -73, 1], 0), (![0, -75, -75, 3], 0),
          (![15, -101, -73, 1], 0), (![32, -64, -64, 32], 0), (![6, -78, -78, 6], 0),
          (![10, -109, -71, 1], 0), (![11, -55, -77, 11], 0), (![14, -70, -77, 7], 0),
          (![4, -92, -75, 1], 0), (![3, -73, -73, 1], 0), (![0, -97, -75, 1], 0),
          (![4, -106, -74, 2], 0), (![2, -96, -76, 2], 0), (![4, -87, -75, 1], 0),
          (![23, -83, -73, 1], 0), (![8, -96, -75, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block025_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 25
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block026Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -100, -75, 1], 0), (![4, -85, -75, 1], 0), (![9, -87, -75, 1], 0),
          (![18, -84, -78, 6], 0), (![0, -114, -70, 2], 0), (![4, -71, -73, 1], 0),
          (![12, -105, -75, 3], 0), (![18, -104, -73, 1], 0), (![5, -102, -75, 1], 0),
          (![8, -101, -75, 1], 0), (![0, -63, -77, 7], 0), (![2, -70, -74, 2], 0),
          (![56, -24, -56, 8], 0), (![16, -91, -75, 1], 0), (![6, -81, -75, 1], 0),
          (![4, -94, -76, 1], 0), (![0, -98, -76, 1], 0), (![0, -105, -75, 1], 0),
          (![4, -105, -75, 1], 0), (![8, -116, -68, 4], 0), (![6, -110, -74, 2], 0),
          (![33, -57, -69, 3], 0), (![19, -95, -75, 1], 0), (![14, -102, -75, 1], 0),
          (![0, -99, -78, 3], 0), (![16, -101, -75, 1], 0), (![9, -111, -73, 1], 0),
          (![6, -118, -66, 2], 0), (![6, -106, -76, 2], 0), (![20, -87, -75, 1], 0),
          (![5, -77, -75, 1], 0), (![0, -104, -76, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block026_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 26
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block027Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -104, -76, 1], 0), (![9, -107, -75, 1], 0), (![10, -107, -75, 1], 0),
          (![2, -108, -76, 2], 0), (![32, -90, -74, 2], 0), (![1, -97, -77, 1], 0),
          (![0, -75, -75, 1], 0), (![33, -66, -66, 33], 0), (![1, -100, -77, 1], 0),
          (![7, -93, -77, 1], 0), (![0, -27, -81, 27], 0), (![24, -106, -74, 2], 0),
          (![52, -68, -68, 4], 0), (![14, -77, -75, 1], 0), (![13, -13, -65, 13], 0),
          (![0, -108, -76, 1], 0), (![12, -94, -77, 1], 0), (![6, -87, -77, 1], 0),
          (![13, -95, -77, 1], 0), (![0, -100, -80, 4], 0), (![22, -70, -74, 2], 0),
          (![1, -105, -77, 1], 0), (![6, -85, -77, 1], 0), (![2, -84, -77, 1], 0),
          (![0, -72, -75, 1], 0), (![27, -105, -75, 3], 0), (![2, -83, -77, 1], 0),
          (![12, -114, -74, 2], 0), (![18, -108, -78, 6], 0), (![3, -107, -77, 1], 0),
          (![7, -83, -77, 1], 0), (![0, -101, -78, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block027_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 27
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block028Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -101, -78, 1], 0), (![24, -105, -75, 1], 0), (![6, -71, -75, 1], 0),
          (![10, -112, -76, 2], 0), (![16, -114, -74, 2], 0), (![2, -109, -77, 1], 0),
          (![11, -107, -77, 1], 0), (![11, -99, -78, 1], 0), (![6, -104, -78, 1], 0),
          (![7, -109, -77, 1], 0), (![13, -107, -77, 1], 0), (![0, -90, -90, 18], 0),
          (![0, -108, -80, 4], 0), (![22, -93, -77, 1], 0), (![24, -117, -69, 3], 0),
          (![8, -110, -77, 1], 0), (![0, -114, -76, 1], 0), (![12, -109, -77, 1], 0),
          (![17, -83, -77, 1], 0), (![28, -116, -68, 4], 0), (![18, -50, -70, 2], 0),
          (![2, -101, -79, 1], 0), (![1, -77, -77, 1], 0), (![7, -96, -79, 1], 0),
          (![16, -103, -78, 1], 0), (![28, -63, -77, 7], 0), (![4, -117, -75, 1], 0),
          (![34, -106, -74, 2], 0), (![34, -68, -68, 34], 0), (![6, -99, -81, 3], 0),
          (![4, -67, -75, 1], 0), (![2, -106, -79, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block028_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 28
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block029Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -90, -81, 3], 0), (![12, -101, -79, 1], 0), (![1, -75, -77, 1], 0),
          (![8, -104, -80, 2], 0), (![42, -94, -74, 2], 0), (![12, -91, -79, 1], 0),
          (![3, -115, -77, 1], 0), (![2, -86, -79, 1], 0), (![23, -99, -78, 1], 0),
          (![6, -115, -77, 1], 0), (![27, -117, -71, 1], 0), (![50, -70, -70, 2], 0),
          (![0, -28, -84, 28], 0), (![17, -101, -79, 1], 0), (![28, -87, -77, 1], 0),
          (![0, -117, -78, 3], 0), (![0, -105, -80, 1], 0), (![2, -111, -79, 1], 0),
          (![24, -63, -75, 3], 0), (![56, -88, -72, 8], 0), (![18, -26, -62, 2], 0),
          (![7, -111, -79, 1], 0), (![6, -117, -77, 1], 0), (![4, -107, -80, 1], 0),
          (![8, -106, -80, 1], 0), (![8, -117, -77, 1], 0), (![20, -117, -75, 1], 0),
          (![44, -98, -74, 2], 0), (![6, -112, -80, 2], 0), (![2, -81, -79, 1], 0),
          (![33, -97, -77, 1], 0), (![0, -110, -80, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block029_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 29
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block030Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -110, -80, 1], 0), (![3, -81, -81, 3], 0), (![2, -119, -77, 1], 0),
          (![0, -114, -80, 2], 0), (![30, -66, -78, 6], 0), (![4, -103, -81, 1], 0),
          (![2, -105, -81, 1], 0), (![0, -94, -81, 1], 0), (![4, -94, -81, 1], 0),
          (![0, -93, -81, 1], 0), (![2, -107, -81, 1], 0), (![0, -106, -82, 2], 0),
          (![0, -120, -80, 8], 0), (![33, -85, -77, 1], 0), (![7, -107, -81, 1], 0),
          (![5, -108, -81, 1], 0), (![3, -119, -78, 1], 0), (![4, -109, -81, 1], 0),
          (![12, -105, -81, 1], 0), (![12, -60, -84, 12], 0), (![4, -90, -82, 2], 0),
          (![15, -99, -81, 1], 0), (![18, -111, -81, 3], 0), (![7, -110, -81, 1], 0),
          (![16, -111, -80, 1], 0), (![22, -111, -79, 1], 0), (![12, -69, -77, 1], 0),
          (![14, -94, -82, 2], 0), (![26, -120, -74, 2], 0), (![10, -89, -81, 1], 0),
          (![17, -105, -81, 1], 0), (![7, -103, -82, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block030_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 30
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block031Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -107, -82, 1], 0), (![45, -87, -75, 1], 0), (![15, -109, -81, 1], 0),
          (![10, -88, -82, 2], 0), (![14, -90, -82, 2], 0), (![3, -75, -81, 3], 0),
          (![10, -113, -81, 1], 0), (![1, -110, -82, 1], 0), (![0, -108, -84, 3], 0),
          (![7, -85, -81, 1], 0), (![20, -93, -81, 1], 0), (![10, -86, -82, 2], 0),
          (![16, -92, -84, 4], 0), (![2, -121, -79, 1], 0), (![0, -83, -81, 1], 0),
          (![23, -111, -80, 1], 0), (![6, -112, -82, 1], 0), (![0, -29, -87, 29], 0),
          (![0, -95, -95, 19], 0), (![20, -96, -84, 4], 0), (![14, -126, -74, 2], 0),
          (![3, -99, -83, 1], 0), (![1, -125, -77, 1], 0), (![12, -108, -84, 3], 0),
          (![0, -96, -83, 1], 0), (![24, -93, -81, 1], 0), (![0, -51, -75, 3], 0),
          (![14, -14, -70, 14], 0), (![4, -108, -84, 2], 0), (![6, -109, -83, 1], 0),
          (![0, -111, -83, 1], 0), (![8, -115, -82, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block031_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 31
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block032Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -94, -83, 1], 0), (![3, -93, -83, 1], 0), (![13, -99, -83, 1], 0),
          (![6, -110, -84, 2], 0), (![10, -118, -82, 2], 0), (![1, -113, -83, 1], 0),
          (![0, -91, -83, 1], 0), (![15, -120, -80, 1], 0), (![1, -114, -83, 1], 0),
          (![36, -99, -81, 3], 0), (![8, -113, -83, 1], 0), (![6, -50, -74, 2], 0),
          (![36, -72, -72, 36], 0), (![19, -83, -81, 1], 0), (![49, -105, -77, 7], 0),
          (![16, -115, -82, 1], 0), (![7, -106, -84, 1], 0), (![19, -101, -83, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block032_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code 32
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Witnesses :
    Fin 33 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block010Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block011Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block012Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block013Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block014Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block015Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block016Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block017Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block018Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block019Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block020Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block021Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block022Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block023Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block024Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block025Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block026Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block027Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block028Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block029Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block030Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block031Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block032Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative091_checked :
    ∀ b : Fin 33,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block010_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block011_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block012_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block013_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block014_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block015_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block016_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block017_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block018_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block019_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block020_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block021_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block022_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block023_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block024_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block025_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block026_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block027_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block028_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block029_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block030_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block031_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Block032_checked

/-- The checked finite certificate for representative 091. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative091 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative091_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative091Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative091_checked

/-- Escalation code for representative 092. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 2, 26)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative092_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 092. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -3, -3, 1], 0), (![0, -4, -3, 1], 0), (![1, -6, -5, 1], 0),
          (![0, -6, -6, 2], 0), (![0, -8, -6, 2], 0), (![4, -2, -5, 1], 0),
          (![0, -10, -5, 1], 0), (![0, -9, -9, 3], 0), (![4, -9, -8, 1], 0),
          (![5, -10, -5, 1], 0), (![0, -12, -9, 3], 0), (![2, -12, -10, 2], 0),
          (![0, -12, -12, 4], 0), (![3, -14, -9, 1], 0), (![1, -12, -11, 1], 0),
          (![2, -13, -11, 1], 0), (![2, -9, -11, 1], 0), (![4, -16, -9, 1], 0),
          (![6, -10, -11, 1], 0), (![0, -16, -12, 4], 0), (![8, -4, -10, 2], 0),
          (![0, -14, -13, 1], 0), (![0, -18, -13, 1], 0), (![4, -13, -13, 1], 0),
          (![0, -16, -14, 1], 0), (![3, -18, -15, 3], 0), (![7, -12, -13, 1], 0),
          (![0, -20, -10, 2], 0), (![0, -18, -18, 6], 0), (![1, -16, -15, 1], 0),
          (![5, -8, -13, 1], 0), (![1, -21, -15, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 092. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -23, -14, 1], 0), (![0, -12, -15, 1], 0), (![4, -12, -15, 1], 0),
          (![8, -18, -16, 2], 0), (![10, -20, -10, 2], 0), (![0, -10, -15, 1], 0),
          (![4, -10, -15, 1], 0), (![0, -21, -21, 7], 0), (![3, -25, -16, 1], 0),
          (![1, -26, -15, 1], 0), (![18, -10, -11, 1], 0), (![0, -24, -18, 6], 0),
          (![4, -24, -20, 4], 0), (![14, -8, -13, 1], 0), (![12, -6, -15, 3], 0),
          (![7, -22, -18, 1], 0), (![3, -23, -19, 1], 0), (![3, -24, -19, 1], 0),
          (![1, -18, -19, 1], 0), (![0, -24, -24, 8], 0), (![6, -28, -18, 2], 0),
          (![1, -28, -19, 1], 0), (![0, -30, -15, 1], 0), (![0, -27, -20, 1], 0),
          (![4, -27, -20, 1], 0), (![9, -26, -19, 1], 0), (![0, -28, -21, 7], 0),
          (![2, -24, -22, 2], 0), (![4, -26, -22, 2], 0), (![0, -30, -15, 3], 0),
          (![1, -20, -21, 1], 0), (![6, -27, -21, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 092. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -27, -27, 9], 0), (![7, -28, -21, 1], 0), (![2, -18, -21, 1], 0),
          (![4, -18, -22, 2], 0), (![8, -32, -18, 2], 0), (![8, -30, -21, 1], 0),
          (![6, -32, -21, 1], 0), (![16, -19, -19, 1], 0), (![2, -25, -23, 1], 0),
          (![0, -24, -23, 1], 0), (![4, -24, -23, 1], 0), (![12, -20, -22, 2], 0),
          (![0, -32, -24, 8], 0), (![7, -30, -23, 1], 0), (![0, -34, -23, 1], 0),
          (![12, -27, -24, 3], 0), (![4, -31, -24, 1], 0), (![5, -34, -23, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 092. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Witnesses :
    Fin 3 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block002Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative092_checked :
    ∀ b : Fin 3,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Block002_checked

/-- The checked finite certificate for representative 092. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative092 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative092_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative092Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative092_checked

/-- Escalation code for representative 093. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 3, 14)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative093_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 093. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![0, 0, -1, 1], 0), (![1, -3, -2, 1], 0), (![0, 0, 0, 2], 0),
          (![0, 0, -2, 2], 0), (![0, -5, -4, 1], 0), (![0, -5, -5, 1], 0),
          (![0, 0, 0, 3], 0), (![3, -8, -4, 1], 0), (![0, -5, -6, 1], 0),
          (![0, 0, -3, 3], 0), (![2, -6, -4, 2], 0), (![0, 0, 0, 4], 0),
          (![5, -10, -5, 1], 0), (![1, -7, -8, 1], 0), (![3, -8, -8, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 093. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Witnesses :
    Fin 1 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Block000Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative093_checked :
    ∀ b : Fin 1,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Block000_checked

/-- The checked finite certificate for representative 093. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative093 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative093_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative093Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative093_checked

/-- Escalation code for representative 094. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 3, 15)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative094_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 094. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![1, 3, 0, 1], 0), (![0, 1, -2, 1], 0), (![0, 0, 0, 2], 0),
          (![2, 6, 0, 2], 0), (![2, -3, -4, 1], 0), (![2, -7, -4, 1], 0),
          (![0, 0, 0, 3], 0), (![3, -8, -5, 1], 0), (![2, -5, -6, 1], 0),
          (![3, 9, 0, 3], 0), (![0, 2, -4, 2], 0), (![0, 0, 0, 4], 0),
          (![7, -5, -6, 1], 0), (![2, -11, -8, 1], 0), (![0, -12, -8, 1], 0),
          (![1, -11, -9, 1], 0), (![12, -3, -4, 1], 0), (![0, -3, -8, 1], 0),
          (![4, 12, 0, 4], 0), (![4, -6, -8, 2], 0), (![3, -13, -10, 1], 0),
          (![1, -7, -10, 1], 0), (![6, -12, -10, 1], 0), (![2, -15, -11, 1], 0),
          (![0, 3, -6, 3], 0), (![5, -17, -8, 1], 0), (![4, -14, -8, 2], 0),
          (![0, 0, 0, 6], 0), (![9, -15, -10, 1], 0), (![0, -9, -12, 1], 0),
          (![7, -18, -9, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 094. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -18, -13, 1], 0), (![4, -19, -12, 1], 0), (![10, -5, -10, 1], 0),
          (![6, -16, -10, 2], 0), (![4, -10, -12, 2], 0), (![1, -19, -14, 1], 0),
          (![9, -19, -12, 1], 0), (![0, 0, 0, 7], 0), (![1, -18, -15, 1], 0),
          (![3, -11, -14, 1], 0), (![6, -21, -14, 1], 0), (![6, 18, 0, 6], 0),
          (![0, 4, -8, 4], 0), (![3, -9, -14, 1], 0), (![6, -9, -12, 3], 0),
          (![6, -22, -15, 1], 0), (![6, -23, -15, 1], 0), (![16, -15, -12, 1], 0),
          (![11, -11, -14, 1], 0), (![0, 0, 0, 8], 0), (![14, -10, -12, 2], 0),
          (![0, -1, -12, 1], 0), (![2, -27, -14, 1], 0), (![1, -25, -17, 1], 0),
          (![0, -22, -18, 1], 0), (![0, -23, -18, 1], 0), (![7, 21, 0, 7], 0),
          (![4, -22, -16, 2], 0), (![0, -24, -16, 2], 0), (![6, -21, -12, 3], 0),
          (![3, -29, -14, 1], 0), (![1, -24, -19, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 094. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 9], 0), (![6, -29, -14, 1], 0), (![2, -29, -18, 1], 0),
          (![2, -22, -18, 2], 0), (![24, -6, -8, 2], 0), (![0, -25, -20, 1], 0),
          (![1, -27, -20, 1], 0), (![0, -20, -20, 1], 0), (![3, -28, -20, 1], 0),
          (![1, -1, -14, 1], 0), (![8, -23, -20, 1], 0), (![0, -6, -16, 2], 0),
          (![8, 24, 0, 8], 0), (![3, -17, -20, 1], 0), (![0, -33, -18, 1], 0),
          (![9, -24, -15, 3], 0), (![3, -32, -20, 1], 0), (![0, -15, -20, 1], 0),
          (![6, -15, -18, 3], 0), (![8, -12, -16, 4], 0), (![6, -26, -20, 2], 0),
          (![4, -29, -22, 1], 0), (![0, -21, -22, 1], 0), (![6, -34, -19, 1], 0),
          (![1, -20, -22, 1], 0), (![5, -21, -22, 1], 0), (![0, -19, -22, 1], 0),
          (![2, -14, -20, 2], 0), (![12, -24, -20, 2], 0), (![5, -19, -22, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 094. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Witnesses :
    Fin 3 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block002Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative094_checked :
    ∀ b : Fin 3,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Block002_checked

/-- The checked finite certificate for representative 094. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative094 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative094_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative094Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative094_checked

/-- Escalation code for representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 3, 16)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![0, -1, -1, 1], 0), (![1, 1, -2, 1], 0), (![0, 0, 0, 2], 0),
          (![0, -2, -2, 2], 0), (![2, 3, -2, 1], 0), (![1, -7, -5, 1], 0),
          (![0, 0, 0, 3], 0), (![0, -4, -6, 1], 0), (![0, -9, -6, 1], 0),
          (![0, -3, -3, 3], 0), (![2, 2, -4, 2], 0), (![0, 0, 0, 4], 0),
          (![3, -11, -7, 1], 0), (![7, -8, -7, 1], 0), (![3, 0, -6, 1], 0),
          (![10, -6, -6, 1], 0), (![0, -13, -9, 1], 0), (![2, -14, -9, 1], 0),
          (![0, -4, -4, 4], 0), (![4, 6, -4, 2], 0), (![0, -15, -10, 1], 0),
          (![0, -14, -11, 1], 0), (![0, -16, -6, 1], 0), (![8, -12, -10, 1], 0),
          (![3, 3, -6, 3], 0), (![2, -13, -12, 1], 0), (![2, -14, -10, 2], 0),
          (![0, 0, 0, 6], 0), (![0, -19, -11, 1], 0), (![2, -15, -13, 1], 0),
          (![7, -12, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -16, -12, 1], 0), (![6, -9, -12, 1], 0), (![0, -17, -14, 1], 0),
          (![0, -8, -12, 2], 0), (![0, -18, -12, 2], 0), (![5, -17, -14, 1], 0),
          (![2, -21, -14, 1], 0), (![0, 0, 0, 7], 0), (![13, -14, -12, 1], 0),
          (![11, -19, -12, 1], 0), (![1, -22, -15, 1], 0), (![0, -6, -6, 6], 0),
          (![4, 4, -8, 4], 0), (![0, -21, -16, 1], 0), (![6, 9, -6, 3], 0),
          (![4, -16, -16, 1], 0), (![0, -24, -16, 1], 0), (![10, -20, -15, 1], 0),
          (![2, -22, -17, 1], 0), (![0, 0, 0, 8], 0), (![6, -22, -14, 2], 0),
          (![3, -24, -17, 1], 0), (![7, -22, -17, 1], 0), (![5, -26, -16, 1], 0),
          (![1, -10, -16, 1], 0), (![11, -15, -16, 1], 0), (![0, -7, -7, 7], 0),
          (![14, -16, -14, 2], 0), (![6, 0, -12, 2], 0), (![3, -21, -15, 3], 0),
          (![4, -23, -19, 1], 0), (![7, -4, -14, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 9], 0), (![13, -25, -16, 1], 0), (![5, -27, -19, 1], 0),
          (![20, -12, -12, 2], 0), (![0, -26, -18, 2], 0), (![1, -27, -20, 1], 0),
          (![6, -23, -20, 1], 0), (![3, -28, -20, 1], 0), (![1, -18, -20, 1], 0),
          (![8, -23, -20, 1], 0), (![3, -25, -21, 1], 0), (![4, -28, -18, 2], 0),
          (![0, -8, -8, 8], 0), (![6, -25, -21, 1], 0), (![3, -30, -21, 1], 0),
          (![0, -12, -18, 3], 0), (![1, -26, -22, 1], 0), (![2, -27, -22, 1], 0),
          (![0, -27, -18, 3], 0), (![8, 12, -8, 4], 0), (![0, -30, -20, 2], 0),
          (![1, -21, -22, 1], 0), (![7, -23, -22, 1], 0), (![8, -24, -22, 1], 0),
          (![11, -32, -20, 1], 0), (![2, -30, -23, 1], 0), (![8, -21, -22, 1], 0),
          (![0, -28, -22, 2], 0), (![0, -32, -12, 2], 0), (![7, -30, -23, 1], 0),
          (![2, -17, -22, 1], 0), (![0, -28, -24, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 11], 0), (![0, -9, -9, 9], 0), (![7, -17, -22, 1], 0),
          (![16, -24, -20, 2], 0), (![6, 6, -12, 6], 0), (![7, -35, -23, 1], 0),
          (![0, -30, -25, 1], 0), (![7, -24, -24, 1], 0), (![5, -22, -24, 1], 0),
          (![3, -33, -25, 1], 0), (![0, -35, -25, 1], 0), (![4, -26, -24, 2], 0),
          (![4, -28, -20, 4], 0), (![5, -35, -25, 1], 0), (![0, -31, -26, 1], 0),
          (![1, -30, -26, 1], 0), (![8, -8, -20, 1], 0), (![1, -35, -26, 1], 0),
          (![11, -33, -25, 1], 0), (![0, 0, 0, 12], 0), (![0, -38, -22, 2], 0),
          (![1, -25, -26, 1], 0), (![9, -33, -21, 3], 0), (![0, -24, -26, 1], 0),
          (![4, -24, -26, 1], 0), (![1, -36, -27, 1], 0), (![2, -37, -27, 1], 0),
          (![4, -30, -26, 2], 0), (![14, -24, -24, 2], 0), (![8, -34, -27, 1], 0),
          (![3, -39, -27, 1], 0), (![19, -32, -24, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -40, -26, 1], 0), (![6, -39, -27, 1], 0), (![1, -41, -27, 1], 0),
          (![16, -32, -24, 2], 0), (![12, -18, -24, 2], 0), (![21, -24, -21, 3], 0),
          (![12, -37, -27, 1], 0), (![0, 0, 0, 13], 0), (![9, 0, -18, 3], 0),
          (![7, 7, -14, 7], 0), (![4, -37, -29, 1], 0), (![0, -34, -28, 2], 0),
          (![0, -16, -24, 4], 0), (![7, -36, -29, 1], 0), (![2, -41, -29, 1], 0),
          (![2, -46, -24, 1], 0), (![16, -40, -26, 1], 0), (![0, -11, -11, 11], 0),
          (![3, -37, -30, 1], 0), (![0, -36, -24, 4], 0), (![10, -34, -28, 2], 0),
          (![6, -37, -30, 1], 0), (![6, -33, -30, 1], 0), (![30, -18, -18, 3], 0),
          (![9, -46, -26, 1], 0), (![1, -43, -30, 1], 0), (![0, -39, -27, 3], 0),
          (![4, -42, -28, 2], 0), (![0, 0, 0, 14], 0), (![0, -41, -31, 1], 0),
          (![4, -41, -31, 1], 0), (![9, -30, -30, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -30, -30, 1], 0), (![4, -47, -29, 1], 0), (![9, -39, -31, 1], 0),
          (![26, -28, -24, 2], 0), (![22, -38, -24, 2], 0), (![1, -39, -32, 1], 0),
          (![3, -41, -32, 1], 0), (![2, -42, -32, 1], 0), (![1, -34, -32, 1], 0),
          (![6, -42, -27, 3], 0), (![2, -33, -32, 1], 0), (![2, -44, -30, 2], 0),
          (![0, -12, -12, 12], 0), (![9, -25, -30, 1], 0), (![1, -31, -32, 1], 0),
          (![8, -44, -32, 1], 0), (![6, -46, -32, 1], 0), (![6, -23, -30, 1], 0),
          (![5, -49, -31, 1], 0), (![8, 8, -16, 8], 0), (![0, -42, -32, 2], 0),
          (![3, -29, -32, 1], 0), (![3, -49, -32, 1], 0), (![7, -48, -32, 1], 0),
          (![12, -32, -32, 1], 0), (![6, -49, -32, 1], 0), (![2, -39, -34, 1], 0),
          (![12, 18, -12, 6], 0), (![8, -32, -32, 2], 0), (![1, -51, -32, 1], 0),
          (![0, -45, -30, 3], 0), (![7, -44, -34, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -48, -34, 1], 0), (![5, -47, -34, 1], 0), (![10, -43, -34, 1], 0),
          (![0, -48, -32, 2], 0), (![20, -40, -30, 2], 0), (![0, -45, -35, 1], 0),
          (![4, -45, -35, 1], 0), (![0, -32, -34, 1], 0), (![4, -32, -34, 1], 0),
          (![1, -48, -35, 1], 0), (![0, -13, -13, 13], 0), (![4, -44, -34, 2], 0),
          (![0, 0, 0, 16], 0), (![0, -42, -33, 3], 0), (![4, -50, -35, 1], 0),
          (![0, -44, -36, 1], 0), (![0, -48, -18, 3], 0), (![4, -53, -34, 1], 0),
          (![0, -39, -36, 1], 0), (![12, -44, -28, 4], 0), (![6, -48, -34, 2], 0),
          (![4, -49, -36, 1], 0), (![3, -53, -35, 1], 0), (![8, -40, -36, 1], 0),
          (![0, -36, -36, 1], 0), (![4, -51, -36, 1], 0), (![1, -46, -37, 1], 0),
          (![14, -44, -34, 2], 0), (![10, -52, -32, 2], 0), (![1, -49, -37, 1], 0),
          (![6, -35, -36, 1], 0), (![24, -36, -30, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -34, -36, 1], 0), (![3, -51, -37, 1], 0), (![9, 9, -18, 9], 0),
          (![2, -20, -32, 2], 0), (![22, -30, -32, 2], 0), (![2, -53, -37, 1], 0),
          (![2, -45, -38, 1], 0), (![0, 0, 0, 17], 0), (![2, -50, -38, 1], 0),
          (![7, -53, -37, 1], 0), (![7, -45, -38, 1], 0), (![0, -14, -14, 14], 0),
          (![28, -32, -28, 4], 0), (![8, -54, -37, 1], 0), (![3, -56, -37, 1], 0),
          (![14, -34, -36, 1], 0), (![7, -40, -38, 1], 0), (![6, -39, -36, 3], 0),
          (![2, -49, -39, 1], 0), (![12, 0, -24, 4], 0), (![6, -42, -30, 6], 0),
          (![0, -52, -39, 1], 0), (![0, -53, -39, 1], 0), (![19, -36, -36, 1], 0),
          (![12, -40, -38, 1], 0), (![2, -54, -39, 1], 0), (![10, -48, -39, 1], 0),
          (![8, -46, -38, 2], 0), (![14, -8, -28, 2], 0), (![7, -54, -39, 1], 0),
          (![14, 21, -14, 7], 0), (![3, -48, -40, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -52, -40, 1], 0), (![1, -53, -40, 1], 0), (![5, -45, -40, 1], 0),
          (![0, 0, 0, 18], 0), (![26, -50, -32, 2], 0), (![4, -58, -39, 1], 0),
          (![0, -57, -33, 3], 0), (![10, -50, -40, 1], 0), (![6, -42, -40, 1], 0),
          (![1, -57, -40, 1], 0), (![0, -51, -41, 1], 0), (![10, -54, -38, 2], 0),
          (![40, -24, -24, 4], 0), (![0, -54, -41, 1], 0), (![1, -55, -41, 1], 0),
          (![6, -58, -40, 1], 0), (![1, -38, -40, 1], 0), (![14, -45, -40, 1], 0),
          (![5, -56, -41, 1], 0), (![0, -52, -36, 4], 0), (![2, -54, -40, 2], 0),
          (![6, -45, -39, 3], 0), (![16, -53, -40, 1], 0), (![24, -56, -36, 1], 0),
          (![21, -36, -36, 3], 0), (![3, -49, -42, 1], 0), (![2, -47, -42, 1], 0),
          (![12, -46, -40, 2], 0), (![6, -56, -40, 2], 0), (![2, -57, -42, 1], 0),
          (![7, -47, -42, 1], 0), (![2, -58, -42, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 19], 0), (![1, -59, -42, 1], 0), (![2, -43, -42, 1], 0),
          (![2, -36, -40, 2], 0), (![16, -46, -40, 2], 0), (![9, -61, -41, 1], 0),
          (![1, -61, -42, 1], 0), (![24, -48, -36, 3], 0), (![13, -62, -40, 1], 0),
          (![3, -41, -42, 1], 0), (![18, -27, -36, 3], 0), (![6, -50, -42, 2], 0),
          (![8, -56, -36, 4], 0), (![16, -51, -42, 1], 0), (![12, -43, -42, 1], 0),
          (![8, -20, -36, 1], 0), (![16, -56, -42, 1], 0), (![11, -61, -42, 1], 0),
          (![6, -39, -42, 1], 0), (![0, -16, -16, 16], 0), (![12, -50, -42, 2], 0),
          (![4, -57, -44, 1], 0), (![2, -59, -44, 1], 0), (![0, -48, -44, 1], 0),
          (![4, -48, -44, 1], 0), (![0, -51, -42, 3], 0), (![2, -61, -44, 1], 0),
          (![6, -60, -42, 2], 0), (![0, -24, -36, 6], 0), (![21, -49, -42, 1], 0),
          (![7, -61, -44, 1], 0), (![5, -62, -44, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![21, -46, -42, 1], 0), (![1, -58, -45, 1], 0), (![12, -59, -44, 1], 0),
          (![2, -52, -44, 2], 0), (![4, -54, -44, 2], 0), (![4, -60, -45, 1], 0),
          (![8, -58, -45, 1], 0), (![7, -64, -44, 1], 0), (![7, -68, -42, 1], 0),
          (![16, -67, -40, 1], 0), (![3, -63, -45, 1], 0), (![0, -54, -36, 6], 0),
          (![16, 24, -16, 8], 0), (![7, -49, -35, 7], 0), (![15, -51, -42, 3], 0),
          (![4, -56, -46, 1], 0), (![3, -60, -46, 1], 0), (![0, -61, -46, 1], 0),
          (![11, 11, -22, 11], 0), (![0, -60, -40, 4], 0), (![2, -42, -44, 2], 0),
          (![2, -39, -44, 1], 0), (![1, -67, -45, 1], 0), (![0, -64, -46, 1], 0),
          (![4, -64, -46, 1], 0), (![9, -51, -46, 1], 0), (![0, -17, -17, 17], 0),
          (![14, -46, -44, 2], 0), (![16, -48, -44, 2], 0), (![6, -63, -42, 3], 0),
          (![3, -61, -47, 1], 0), (![5, -66, -46, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block011Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 21], 0), (![2, -63, -47, 1], 0), (![1, -64, -47, 1], 0),
          (![22, -64, -40, 2], 0), (![4, -60, -46, 2], 0), (![7, -63, -47, 1], 0),
          (![11, -59, -47, 1], 0), (![4, -44, -46, 1], 0), (![4, -72, -44, 1], 0),
          (![4, -69, -46, 1], 0), (![2, -67, -47, 1], 0), (![16, -42, -44, 2], 0),
          (![0, -56, -44, 4], 0), (![2, -55, -48, 1], 0), (![7, -67, -47, 1], 0),
          (![39, -42, -36, 3], 0), (![2, -34, -44, 1], 0), (![2, -65, -48, 1], 0),
          (![33, -57, -36, 3], 0), (![0, -64, -24, 4], 0), (![14, -60, -46, 2], 0),
          (![7, -65, -48, 1], 0), (![8, -69, -47, 1], 0), (![2, -50, -48, 1], 0),
          (![3, -40, -46, 1], 0), (![12, -55, -48, 1], 0), (![0, -63, -49, 1], 0),
          (![4, -34, -44, 2], 0), (![0, -56, -48, 2], 0), (![5, -63, -49, 1], 0),
          (![8, -71, -47, 1], 0), (![2, -70, -48, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block011_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 11
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block012Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -26, -42, 1], 0), (![3, -66, -45, 3], 0), (![4, -67, -49, 1], 0),
          (![0, 0, 0, 22], 0), (![0, -18, -18, 18], 0), (![4, -68, -49, 1], 0),
          (![2, -69, -49, 1], 0), (![9, -74, -46, 1], 0), (![0, -60, -50, 1], 0),
          (![1, -63, -50, 1], 0), (![0, -65, -50, 1], 0), (![14, -34, -44, 2], 0),
          (![32, -48, -40, 4], 0), (![5, -65, -50, 1], 0), (![0, -55, -50, 1], 0),
          (![17, -50, -48, 1], 0), (![3, -68, -50, 1], 0), (![5, -55, -50, 1], 0),
          (![5, -72, -49, 1], 0), (![12, 12, -24, 12], 0), (![14, -70, -46, 2], 0),
          (![2, -75, -48, 1], 0), (![0, -63, -48, 3], 0), (![3, -52, -50, 1], 0),
          (![13, -58, -50, 1], 0), (![1, -65, -51, 1], 0), (![5, -64, -51, 1], 0),
          (![0, -60, -50, 2], 0), (![14, -48, -48, 2], 0), (![7, -74, -49, 1], 0),
          (![0, -69, -51, 1], 0), (![5, -50, -50, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block012_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 12
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block013Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -72, -50, 1], 0), (![1, -70, -51, 1], 0), (![10, -66, -51, 1], 0),
          (![10, -44, -48, 2], 0), (![6, -66, -50, 2], 0), (![18, 27, -18, 9], 0),
          (![8, -70, -51, 1], 0), (![0, 0, 0, 23], 0), (![12, -48, -48, 3], 0),
          (![1, -61, -52, 1], 0), (![9, -71, -51, 1], 0), (![0, -70, -50, 2], 0),
          (![8, -52, -48, 4], 0), (![3, -69, -52, 1], 0), (![6, -59, -52, 1], 0),
          (![0, -28, -42, 7], 0), (![16, -72, -50, 1], 0), (![0, -19, -19, 19], 0),
          (![0, -45, -50, 1], 0), (![8, -56, -40, 8], 0), (![10, -70, -50, 2], 0),
          (![0, -76, -51, 1], 0), (![11, -69, -52, 1], 0), (![0, -72, -48, 3], 0),
          (![1, -74, -52, 1], 0), (![21, -78, -45, 1], 0), (![30, -60, -45, 3], 0),
          (![0, -62, -52, 2], 0), (![2, -60, -52, 2], 0), (![19, -69, -51, 1], 0),
          (![7, -53, -52, 1], 0), (![12, -72, -52, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block013_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 13
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block014Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -76, -52, 1], 0), (![16, -59, -52, 1], 0), (![0, -63, -42, 7], 0),
          (![16, -16, -40, 2], 0), (![2, -70, -52, 2], 0), (![6, -51, -52, 1], 0),
          (![12, -53, -52, 1], 0), (![13, -74, -52, 1], 0), (![0, -68, -54, 1], 0),
          (![6, -66, -51, 3], 0), (![5, -67, -54, 1], 0), (![22, -66, -50, 2], 0),
          (![0, 0, 0, 24], 0), (![2, -61, -54, 1], 0), (![0, -81, -51, 1], 0),
          (![4, -72, -54, 1], 0), (![22, -62, -52, 1], 0), (![2, -59, -54, 1], 0),
          (![10, -63, -54, 1], 0), (![0, -76, -44, 4], 0), (![2, -50, -52, 2], 0),
          (![7, -59, -54, 1], 0), (![9, -73, -54, 1], 0), (![28, -52, -50, 1], 0),
          (![2, -86, -44, 1], 0), (![13, 13, -26, 13], 0), (![0, -77, -54, 1], 0),
          (![18, -66, -42, 6], 0), (![0, -48, -52, 2], 0), (![3, -72, -55, 1], 0),
          (![9, -72, -51, 3], 0), (![1, -38, -50, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block014_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 14
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block015Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -54, -54, 1], 0), (![6, -73, -55, 1], 0), (![10, -70, -55, 1], 0),
          (![8, -48, -52, 2], 0), (![2, -72, -54, 2], 0), (![17, -61, -54, 1], 0),
          (![11, -72, -55, 1], 0), (![10, -78, -54, 1], 0), (![0, -52, -54, 1], 0),
          (![9, -75, -55, 1], 0), (![0, -71, -56, 1], 0), (![4, -74, -54, 2], 0),
          (![8, -60, -52, 4], 0), (![21, -66, -51, 3], 0), (![16, -68, -55, 1], 0),
          (![4, -64, -56, 1], 0), (![15, -78, -48, 3], 0), (![3, -75, -56, 1], 0),
          (![10, -69, -56, 1], 0), (![28, -48, -48, 4], 0), (![16, -68, -54, 2], 0),
          (![4, -61, -56, 1], 0), (![11, -65, -56, 1], 0), (![3, -60, -56, 1], 0),
          (![13, -70, -56, 1], 0), (![0, -59, -56, 1], 0), (![0, -79, -56, 1], 0),
          (![6, -78, -54, 2], 0), (![38, -64, -48, 2], 0), (![2, -73, -57, 1], 0),
          (![3, -74, -57, 1], 0), (![3, -30, -48, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block015_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 15
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block016Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -60, -56, 1], 0), (![1, -76, -57, 1], 0), (![33, -45, -48, 3], 0),
          (![16, -80, -52, 2], 0), (![12, -78, -54, 2], 0), (![8, -83, -55, 1], 0),
          (![8, -76, -57, 1], 0), (![2, -86, -54, 1], 0), (![11, -80, -56, 1], 0),
          (![3, -79, -57, 1], 0), (![10, -81, -56, 1], 0), (![2, -82, -54, 2], 0),
          (![32, -64, -48, 4], 0), (![0, -87, -54, 1], 0), (![1, -81, -57, 1], 0),
          (![0, -84, -56, 1], 0), (![4, -84, -56, 1], 0), (![0, -21, -21, 21], 0),
          (![2, -82, -57, 1], 0), (![24, -36, -48, 4], 0), (![42, -48, -42, 6], 0),
          (![17, -73, -57, 1], 0), (![2, -83, -57, 1], 0), (![15, -56, -56, 1], 0),
          (![24, -52, -54, 1], 0), (![11, -81, -57, 1], 0), (![1, -84, -57, 1], 0),
          (![24, -74, -54, 2], 0), (![0, 0, 0, 26], 0), (![13, -81, -57, 1], 0),
          (![0, -73, -59, 1], 0), (![25, -66, -56, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block016_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 16
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block017Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -86, -56, 1], 0), (![2, -76, -59, 1], 0), (![12, -83, -57, 1], 0),
          (![18, 0, -36, 6], 0), (![14, 14, -28, 14], 0), (![4, -78, -59, 1], 0),
          (![9, -63, -45, 9], 0), (![15, -88, -54, 1], 0), (![5, -42, -54, 1], 0),
          (![9, -77, -59, 1], 0), (![2, -81, -59, 1], 0), (![8, -74, -58, 2], 0),
          (![0, -68, -56, 4], 0), (![0, -82, -59, 1], 0), (![4, -82, -59, 1], 0),
          (![10, -42, -54, 1], 0), (![13, -50, -56, 1], 0), (![0, -75, -60, 1], 0),
          (![1, -77, -60, 1], 0), (![0, -32, -48, 8], 0), (![14, -72, -58, 2], 0),
          (![12, -69, -57, 3], 0), (![8, -73, -60, 1], 0), (![0, -80, -60, 1], 0),
          (![21, -12, -42, 3], 0), (![3, -67, -60, 1], 0), (![8, -89, -57, 1], 0),
          (![4, -82, -58, 2], 0), (![4, -92, -48, 2], 0), (![0, -65, -60, 1], 0),
          (![1, -83, -60, 1], 0), (![6, -82, -60, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block017_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 17
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block018Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -68, -60, 1], 0), (![13, -77, -60, 1], 0), (![11, -67, -60, 1], 0),
          (![32, -80, -52, 2], 0), (![0, -22, -22, 22], 0), (![4, -76, -61, 1], 0),
          (![6, -75, -61, 1], 0), (![0, 0, 0, 27], 0), (![13, -94, -52, 1], 0),
          (![0, -81, -61, 1], 0), (![39, -75, -48, 3], 0), (![6, -74, -60, 2], 0),
          (![0, -72, -48, 8], 0), (![8, -80, -61, 1], 0), (![10, -79, -61, 1], 0),
          (![0, -60, -60, 1], 0), (![4, -60, -60, 1], 0), (![14, -87, -59, 1], 0),
          (![5, -84, -61, 1], 0), (![20, -68, -56, 4], 0), (![12, -74, -60, 2], 0),
          (![12, -92, -57, 1], 0), (![2, -77, -62, 1], 0), (![1, -74, -62, 1], 0),
          (![1, -58, -60, 1], 0), (![15, -81, -57, 3], 0), (![1, -71, -62, 1], 0),
          (![12, -66, -60, 2], 0), (![60, -36, -36, 6], 0), (![6, -81, -62, 1], 0),
          (![1, -69, -62, 1], 0), (![15, -44, -56, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block018_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 18
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block019Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -84, -62, 1], 0), (![14, -84, -61, 1], 0), (![12, -77, -62, 1], 0),
          (![18, -92, -52, 2], 0), (![2, -86, -60, 2], 0), (![11, -71, -62, 1], 0),
          (![20, -85, -60, 1], 0), (![1, -66, -62, 1], 0), (![6, -86, -62, 1], 0),
          (![2, -87, -62, 1], 0), (![2, -80, -63, 1], 0), (![0, -78, -54, 6], 0),
          (![8, -84, -56, 4], 0), (![7, -87, -62, 1], 0), (![3, -81, -60, 3], 0),
          (![3, -64, -62, 1], 0), (![7, -88, -62, 1], 0), (![3, -89, -62, 1], 0),
          (![2, -85, -63, 1], 0), (![0, 0, 0, 28], 0), (![0, -82, -62, 2], 0),
          (![22, 33, -22, 11], 0), (![7, -85, -63, 1], 0), (![2, -62, -62, 1], 0),
          (![11, -64, -62, 1], 0), (![1, -91, -62, 1], 0), (![0, -23, -23, 23], 0),
          (![8, -82, -62, 2], 0), (![18, -60, -60, 2], 0), (![18, -69, -60, 3], 0),
          (![4, -77, -64, 1], 0), (![5, -78, -64, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block019_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 19
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block020Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -84, -60, 3], 0), (![4, -83, -64, 1], 0), (![2, -90, -63, 1], 0),
          (![20, -60, -60, 2], 0), (![8, -94, -58, 2], 0), (![26, -87, -60, 1], 0),
          (![21, -77, -49, 7], 0), (![10, -82, -64, 1], 0), (![1, -94, -62, 1], 0),
          (![4, -87, -64, 1], 0), (![7, -71, -64, 1], 0), (![18, -78, -62, 2], 0),
          (![52, -56, -48, 4], 0), (![8, -97, -60, 1], 0), (![9, -87, -64, 1], 0),
          (![3, -54, -60, 3], 0), (![4, -68, -64, 1], 0), (![1, -82, -65, 1], 0),
          (![24, -69, -60, 3], 0), (![44, -76, -48, 4], 0), (![2, -78, -64, 2], 0),
          (![6, -83, -65, 1], 0), (![5, -85, -65, 1], 0), (![2, -66, -64, 1], 0),
          (![0, -92, -64, 1], 0), (![3, -87, -65, 1], 0), (![1, -88, -65, 1], 0),
          (![6, -82, -64, 2], 0), (![4, -84, -64, 2], 0), (![10, -85, -65, 1], 0),
          (![4, -93, -64, 1], 0), (![11, -96, -62, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block020_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 20
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block021Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 29], 0), (![9, -75, -63, 3], 0), (![5, -90, -65, 1], 0),
          (![2, -68, -64, 2], 0), (![12, -84, -54, 6], 0), (![0, -79, -66, 1], 0),
          (![1, -85, -66, 1], 0), (![4, -84, -66, 1], 0), (![0, -76, -66, 1], 0),
          (![10, -90, -65, 1], 0), (![1, -75, -66, 1], 0), (![4, -66, -64, 2], 0),
          (![4, -88, -60, 4], 0), (![10, -81, -66, 1], 0), (![6, -93, -65, 1], 0),
          (![5, -74, -66, 1], 0), (![1, -90, -66, 1], 0), (![11, -85, -66, 1], 0),
          (![19, -85, -65, 1], 0), (![0, -24, -24, 24], 0), (![18, -50, -60, 2], 0),
          (![0, -71, -66, 1], 0), (![18, -75, -63, 3], 0), (![19, -92, -64, 1], 0),
          (![1, -70, -66, 1], 0), (![1, -84, -67, 1], 0), (![1, -86, -67, 1], 0),
          (![2, -62, -64, 2], 0), (![16, -88, -64, 2], 0), (![7, -83, -67, 1], 0),
          (![8, -84, -67, 1], 0), (![13, -90, -66, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block021_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 21
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block022Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -94, -66, 1], 0), (![15, -89, -66, 1], 0), (![6, -89, -67, 1], 0),
          (![12, -92, -64, 2], 0), (![12, -46, -60, 2], 0), (![9, -90, -63, 3], 0),
          (![15, -91, -66, 1], 0), (![0, -96, -66, 1], 0), (![0, -36, -54, 9], 0),
          (![13, -86, -67, 1], 0), (![2, -93, -67, 1], 0), (![10, -98, -62, 2], 0),
          (![16, 16, -32, 16], 0), (![11, -95, -66, 1], 0), (![3, -94, -67, 1], 0),
          (![14, -94, -66, 1], 0), (![9, -66, -66, 1], 0), (![6, -94, -67, 1], 0),
          (![13, -91, -67, 1], 0), (![0, -84, -64, 4], 0), (![6, -58, -64, 2], 0),
          (![49, -56, -49, 7], 0), (![3, -96, -67, 1], 0), (![3, -78, -66, 3], 0),
          (![24, -76, -66, 1], 0), (![6, -96, -67, 1], 0), (![6, -81, -66, 3], 0),
          (![6, -98, -64, 2], 0), (![14, -96, -64, 2], 0), (![13, -65, -66, 1], 0),
          (![7, -97, -67, 1], 0), (![2, -54, -64, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block022_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 22
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block023Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![25, -74, -66, 1], 0), (![22, -83, -67, 1], 0), (![0, -87, -69, 1], 0),
          (![24, -64, -64, 2], 0), (![12, -98, -64, 2], 0), (![2, -89, -69, 1], 0),
          (![7, -86, -69, 1], 0), (![11, -100, -66, 1], 0), (![21, 0, -42, 7], 0),
          (![0, -81, -54, 9], 0), (![9, -88, -69, 1], 0), (![4, -78, -68, 2], 0),
          (![24, 36, -24, 12], 0), (![9, -61, -66, 1], 0), (![5, -93, -69, 1], 0),
          (![0, -52, -64, 1], 0), (![26, -70, -66, 1], 0), (![9, -92, -69, 1], 0),
          (![10, -92, -69, 1], 0), (![16, -64, -64, 4], 0), (![2, -102, -64, 2], 0),
          (![10, -93, -69, 1], 0), (![15, -88, -69, 1], 0), (![0, -104, -66, 1], 0),
          (![3, -88, -70, 1], 0), (![1, -83, -70, 1], 0), (![6, -87, -70, 1], 0),
          (![0, -90, -60, 6], 0), (![14, -88, -68, 2], 0), (![8, -87, -70, 1], 0),
          (![3, -63, -66, 3], 0), (![4, -80, -70, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block023_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 23
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block024Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 31], 0), (![19, -87, -69, 1], 0), (![1, -104, -67, 1], 0),
          (![0, -96, -68, 2], 0), (![10, -94, -68, 2], 0), (![1, -77, -70, 1], 0),
          (![27, -93, -67, 1], 0), (![11, -92, -70, 1], 0), (![13, -82, -70, 1], 0),
          (![11, -93, -70, 1], 0), (![3, -97, -70, 1], 0), (![20, -86, -68, 2], 0),
          (![0, -96, -64, 4], 0), (![21, -69, -66, 3], 0), (![0, -91, -71, 1], 0),
          (![10, -106, -66, 1], 0), (![24, -72, -66, 3], 0), (![5, -91, -71, 1], 0),
          (![9, -75, -70, 1], 0), (![40, -80, -60, 4], 0), (![0, -90, -70, 2], 0),
          (![4, -94, -71, 1], 0), (![3, -95, -71, 1], 0), (![4, -100, -70, 1], 0),
          (![3, -72, -70, 1], 0), (![6, -95, -71, 1], 0), (![5, -96, -71, 1], 0),
          (![8, -90, -70, 2], 0), (![0, -64, -68, 2], 0), (![9, -103, -69, 1], 0),
          (![15, -75, -70, 1], 0), (![33, -96, -60, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block024_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 24
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block025Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![34, -58, -64, 1], 0), (![10, -96, -71, 1], 0), (![6, -90, -69, 3], 0),
          (![8, -64, -68, 2], 0), (![2, -96, -70, 2], 0), (![3, -103, -70, 1], 0),
          (![6, -91, -72, 1], 0), (![1, -94, -72, 1], 0), (![7, -92, -72, 1], 0),
          (![17, 17, -34, 17], 0), (![10, -99, -71, 1], 0), (![0, -26, -26, 26], 0),
          (![8, -88, -68, 4], 0), (![3, -81, -72, 1], 0), (![20, -89, -71, 1], 0),
          (![12, -88, -72, 1], 0), (![2, -98, -72, 1], 0), (![24, -63, -66, 3], 0),
          (![3, -79, -72, 1], 0), (![0, 0, 0, 32], 0), (![0, -84, -66, 6], 0),
          (![6, -79, -72, 1], 0), (![11, -77, -55, 11], 0), (![70, -42, -42, 7], 0),
          (![28, -88, -70, 1], 0), (![2, -90, -73, 1], 0), (![1, -101, -72, 1], 0),
          (![8, -100, -70, 2], 0), (![0, -88, -72, 2], 0), (![2, -95, -73, 1], 0),
          (![18, -91, -72, 1], 0), (![2, -102, -72, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block025_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 25
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block026Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![16, -96, -72, 1], 0), (![7, -95, -73, 1], 0), (![25, -91, -71, 1], 0),
          (![0, -96, -36, 6], 0), (![8, -106, -68, 2], 0), (![12, -90, -73, 1], 0),
          (![21, -90, -69, 3], 0), (![11, -76, -72, 1], 0), (![3, -104, -72, 1], 0),
          (![2, -100, -73, 1], 0), (![0, -91, -63, 7], 0), (![0, -78, -72, 2], 0),
          (![24, -88, -56, 8], 0), (![7, -100, -73, 1], 0), (![7, -73, -72, 1], 0),
          (![0, -92, -74, 1], 0), (![0, -88, -74, 1], 0), (![4, -93, -74, 1], 0),
          (![29, -89, -71, 1], 0), (![12, -96, -68, 4], 0), (![8, -98, -72, 2], 0),
          (![6, -51, -66, 3], 0), (![5, -97, -74, 1], 0), (![7, -96, -74, 1], 0),
          (![0, -84, -72, 3], 0), (![2, -99, -74, 1], 0), (![10, -87, -74, 1], 0),
          (![6, -106, -70, 2], 0), (![16, -80, -72, 2], 0), (![7, -99, -74, 1], 0),
          (![2, -101, -74, 1], 0), (![5, -82, -74, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block026_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 26
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block027Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![13, -106, -72, 1], 0), (![9, -83, -74, 1], 0), (![7, -101, -74, 1], 0),
          (![0, -72, -72, 2], 0), (![8, -102, -72, 2], 0), (![0, -103, -74, 1], 0),
          (![0, -95, -75, 1], 0), (![0, 0, 0, 33], 0), (![9, -102, -74, 1], 0),
          (![1, -97, -75, 1], 0), (![0, -27, -27, 27], 0), (![2, -92, -74, 2], 0),
          (![28, -88, -68, 4], 0), (![15, -83, -74, 1], 0), (![26, 39, -26, 13], 0),
          (![19, -88, -74, 1], 0), (![20, -92, -74, 1], 0), (![5, -100, -75, 1], 0),
          (![19, -97, -74, 1], 0), (![20, -104, -64, 4], 0), (![2, -98, -74, 2], 0),
          (![3, -102, -75, 1], 0), (![0, -107, -74, 1], 0), (![21, -106, -72, 1], 0),
          (![7, -76, -74, 1], 0), (![21, -51, -66, 3], 0), (![6, -103, -75, 1], 0),
          (![12, -70, -72, 2], 0), (![48, -72, -60, 6], 0), (![1, -95, -76, 1], 0),
          (![0, -105, -75, 1], 0), (![1, -90, -76, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block027_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 27
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block028Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -76, -74, 1], 0), (![0, -99, -76, 1], 0), (![4, -99, -76, 1], 0),
          (![10, -68, -72, 2], 0), (![6, -102, -74, 2], 0), (![0, -101, -76, 1], 0),
          (![4, -101, -76, 1], 0), (![20, -60, -70, 1], 0), (![5, -86, -76, 1], 0),
          (![1, -85, -76, 1], 0), (![6, -107, -75, 1], 0), (![18, 18, -36, 18], 0),
          (![4, -40, -64, 4], 0), (![3, -108, -75, 1], 0), (![21, -105, -69, 3], 0),
          (![4, -104, -76, 1], 0), (![15, -96, -76, 1], 0), (![1, -105, -76, 1], 0),
          (![16, -95, -76, 1], 0), (![44, -60, -64, 4], 0), (![4, -106, -74, 2], 0),
          (![2, -97, -77, 1], 0), (![1, -99, -77, 1], 0), (![5, -106, -76, 1], 0),
          (![16, -100, -76, 1], 0), (![14, -98, -63, 7], 0), (![3, -101, -77, 1], 0),
          (![4, -90, -76, 2], 0), (![0, 0, 0, 34], 0), (![0, -90, -75, 3], 0),
          (![2, -103, -77, 1], 0), (![15, -84, -76, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block028_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 28
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block029Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![21, -72, -72, 3], 0), (![1, -104, -77, 1], 0), (![7, -103, -77, 1], 0),
          (![4, -100, -76, 2], 0), (![14, -106, -74, 2], 0), (![13, -99, -77, 1], 0),
          (![8, -104, -77, 1], 0), (![1, -110, -76, 1], 0), (![19, -72, -74, 1], 0),
          (![9, -109, -76, 1], 0), (![6, -106, -77, 1], 0), (![14, -90, -76, 2], 0),
          (![0, -28, -28, 28], 0), (![8, -106, -77, 1], 0), (![5, -111, -76, 1], 0),
          (![15, -66, -72, 3], 0), (![4, -76, -76, 1], 0), (![24, -99, -76, 1], 0),
          (![9, -99, -75, 3], 0), (![56, -64, -56, 8], 0), (![16, -108, -74, 2], 0),
          (![18, -101, -77, 1], 0), (![6, -109, -77, 1], 0), (![26, -90, -76, 1], 0),
          (![15, -68, -74, 1], 0), (![8, -109, -77, 1], 0), (![8, -75, -76, 1], 0),
          (![6, -112, -74, 2], 0), (![28, -68, -72, 2], 0), (![1, -111, -77, 1], 0),
          (![21, -101, -77, 1], 0), (![11, -40, -66, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block029_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 29
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block030Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -114, -76, 1], 0), (![0, -105, -75, 3], 0), (![2, -112, -77, 1], 0),
          (![14, -80, -76, 2], 0), (![12, -78, -72, 6], 0), (![4, -98, -79, 1], 0),
          (![0, -102, -79, 1], 0), (![10, -114, -76, 1], 0), (![25, -106, -76, 1], 0),
          (![5, -102, -79, 1], 0), (![2, -104, -79, 1], 0), (![4, -98, -78, 2], 0),
          (![24, 0, -48, 8], 0), (![23, -104, -77, 1], 0), (![7, -104, -79, 1], 0),
          (![14, -114, -76, 1], 0), (![20, -76, -76, 1], 0), (![10, -103, -79, 1], 0),
          (![16, -111, -77, 1], 0), (![12, -84, -60, 12], 0), (![0, -104, -78, 2], 0),
          (![0, -108, -79, 1], 0), (![15, -105, -75, 3], 0), (![1, -70, -76, 1], 0),
          (![33, -90, -76, 1], 0), (![2, -109, -79, 1], 0), (![10, -107, -79, 1], 0),
          (![0, -106, -78, 2], 0), (![38, -72, -72, 2], 0), (![3, -97, -80, 1], 0),
          (![1, -103, -80, 1], 0), (![6, -98, -80, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block030_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 30
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block031Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -102, -80, 1], 0), (![1, -93, -80, 1], 0), (![14, -107, -79, 1], 0),
          (![24, -80, -76, 2], 0), (![4, -108, -78, 2], 0), (![0, -93, -78, 3], 0),
          (![1, -107, -80, 1], 0), (![6, -54, -72, 1], 0), (![3, -90, -78, 3], 0),
          (![9, -105, -80, 1], 0), (![10, -105, -80, 1], 0), (![20, -96, -78, 2], 0),
          (![16, -92, -76, 4], 0), (![13, -103, -80, 1], 0), (![14, -95, -80, 1], 0),
          (![3, -88, -80, 1], 0), (![10, -90, -80, 1], 0), (![0, -29, -29, 29], 0),
          (![19, 19, -38, 19], 0), (![28, -16, -56, 4], 0), (![14, -108, -78, 2], 0),
          (![3, -100, -81, 1], 0), (![0, -104, -81, 1], 0), (![24, -24, -60, 3], 0),
          (![3, -112, -80, 1], 0), (![3, -105, -81, 1], 0), (![3, -105, -78, 3], 0),
          (![28, 42, -28, 14], 0), (![6, -96, -80, 2], 0), (![10, -101, -81, 1], 0),
          (![11, -100, -81, 1], 0), (![16, -108, -80, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block031_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 31
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block032Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![14, -110, -80, 1], 0), (![0, -109, -81, 1], 0), (![4, -109, -81, 1], 0),
          (![6, -104, -80, 2], 0), (![2, -106, -80, 2], 0), (![3, -110, -81, 1], 0),
          (![13, -105, -81, 1], 0), (![9, -58, -74, 1], 0), (![1, -82, -80, 1], 0),
          (![33, -99, -75, 3], 0), (![14, -106, -81, 1], 0), (![10, -90, -80, 2], 0),
          (![0, 0, 0, 36], 0), (![1, -101, -82, 1], 0), (![0, -105, -70, 7], 0),
          (![2, -98, -82, 1], 0), (![1, -106, -82, 1], 0), (![6, -99, -82, 1], 0),
          (![2, -107, -82, 1], 0), (![52, -100, -64, 4], 0), (![8, -116, -78, 2], 0),
          (![4, -114, -81, 1], 0), (![1, -109, -82, 1], 0), (![8, -96, -82, 1], 0),
          (![6, -94, -82, 1], 0), (![3, -115, -81, 1], 0), (![9, -114, -81, 1], 0),
          (![0, -114, -66, 6], 0), (![20, -100, -80, 2], 0), (![3, -111, -82, 1], 0),
          (![3, -75, -78, 3], 0), (![7, -92, -82, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block032_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 32
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block033Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -108, -82, 1], 0), (![6, -91, -82, 1], 0), (![16, -101, -82, 1], 0),
          (![12, -84, -80, 2], 0), (![2, -114, -80, 2], 0), (![1, -89, -82, 1], 0),
          (![11, -111, -82, 1], 0), (![1, -114, -82, 1], 0), (![0, -44, -66, 11], 0),
          (![18, -99, -82, 1], 0), (![8, -89, -82, 1], 0), (![0, -102, -82, 2], 0),
          (![20, -108, -76, 4], 0), (![27, -99, -63, 9], 0), (![3, -126, -77, 1], 0),
          (![13, -78, -80, 1], 0), (![0, -72, -78, 3], 0), (![24, -109, -81, 1], 0),
          (![21, -99, -82, 1], 0), (![80, -48, -48, 8], 0), (![0, -108, -82, 2], 0),
          (![2, -117, -82, 1], 0), (![10, -119, -81, 1], 0), (![22, -98, -82, 1], 0),
          (![28, -112, -80, 1], 0), (![7, -117, -82, 1], 0), (![16, -89, -82, 1], 0),
          (![2, -110, -82, 2], 0), (![12, -116, -80, 2], 0), (![5, -121, -81, 1], 0),
          (![11, -120, -81, 1], 0), (![12, -72, -78, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block033_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 33
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block034Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -106, -84, 1], 0), (![0, -107, -84, 1], 0), (![3, -108, -81, 3], 0),
          (![2, -76, -80, 2], 0), (![28, -90, -80, 2], 0), (![7, -101, -84, 1], 0),
          (![0, -97, -84, 1], 0), (![0, 0, 0, 37], 0), (![10, -102, -84, 1], 0),
          (![5, -97, -84, 1], 0), (![30, -117, -79, 1], 0), (![10, -112, -82, 2], 0),
          (![0, -104, -72, 8], 0), (![0, -113, -84, 1], 0), (![4, -113, -84, 1], 0),
          (![2, -94, -84, 1], 0), (![2, -114, -84, 1], 0), (![6, -111, -81, 3], 0),
          (![15, -103, -84, 1], 0), (![4, -108, -80, 4], 0), (![12, -90, -78, 6], 0),
          (![16, -119, -82, 1], 0), (![15, -129, -76, 1], 0), (![4, -92, -84, 1], 0),
          (![17, -106, -84, 1], 0), (![0, -99, -66, 11], 0), (![1, -108, -85, 1], 0),
          (![32, -106, -80, 2], 0), (![48, -112, -72, 2], 0), (![0, -98, -77, 7], 0),
          (![4, -110, -85, 1], 0), (![26, -114, -82, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block034_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 34
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block035Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -108, -84, 1], 0), (![1, -112, -85, 1], 0), (![2, -89, -84, 1], 0),
          (![42, -72, -72, 6], 0), (![6, -98, -84, 2], 0), (![11, -108, -85, 1], 0),
          (![24, -102, -81, 3], 0), (![0, -88, -84, 1], 0), (![4, -88, -84, 1], 0),
          (![0, -115, -85, 1], 0), (![4, -115, -85, 1], 0), (![4, -94, -84, 2], 0),
          (![24, -92, -80, 4], 0), (![31, -91, -82, 1], 0), (![5, -87, -84, 1], 0),
          (![1, -126, -82, 1], 0), (![0, -112, -42, 7], 0), (![3, -117, -85, 1], 0),
          (![34, -114, -81, 1], 0), (![12, -112, -80, 4], 0), (![4, -114, -84, 2], 0),
          (![9, -117, -81, 3], 0), (![0, -111, -86, 1], 0), (![5, -122, -84, 1], 0),
          (![57, -96, -72, 3], 0), (![4, -101, -86, 1], 0), (![11, -117, -85, 1], 0),
          (![14, -94, -84, 2], 0), (![4, -116, -84, 2], 0), (![13, -91, -65, 13], 0),
          (![9, -101, -86, 1], 0), (![5, -114, -86, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block035_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 35
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block036Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![33, -114, -82, 1], 0), (![0, -31, -31, 31], 0), (![6, -115, -86, 1], 0),
          (![0, 0, 0, 38], 0), (![2, -118, -84, 2], 0), (![8, -115, -86, 1], 0),
          (![23, -108, -85, 1], 0), (![24, -120, -78, 3], 0), (![20, -88, -84, 1], 0),
          (![16, -105, -86, 1], 0), (![18, -117, -81, 3], 0), (![4, -86, -84, 2], 0),
          (![4, -72, -80, 4], 0), (![0, -119, -86, 1], 0), (![3, -109, -87, 1], 0),
          (![16, -100, -86, 1], 0), (![18, -110, -86, 1], 0), (![2, -112, -87, 1], 0),
          (![2, -113, -87, 1], 0), (![32, -92, -80, 4], 0), (![18, -122, -82, 2], 0),
          (![3, -114, -87, 1], 0), (![7, -113, -87, 1], 0), (![8, -120, -86, 1], 0),
          (![59, -96, -76, 1], 0), (![3, -123, -81, 3], 0), (![5, -91, -86, 1], 0),
          (![2, -122, -84, 2], 0), (![48, -96, -72, 6], 0), (![12, -112, -87, 1], 0),
          (![8, -116, -87, 1], 0), (![4, -128, -84, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block036_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 36
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block037Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -90, -86, 1], 0), (![10, -91, -86, 1], 0), (![1, -119, -87, 1], 0),
          (![26, -124, -80, 2], 0), (![6, -82, -84, 2], 0), (![16, -111, -87, 1], 0),
          (![14, -121, -86, 1], 0), (![4, -124, -86, 1], 0), (![2, -110, -88, 1], 0),
          (![17, -112, -87, 1], 0), (![2, -105, -88, 1], 0), (![36, -54, -72, 6], 0),
          (![12, -100, -84, 4], 0), (![11, -119, -87, 1], 0), (![63, -72, -63, 9], 0),
          (![35, -112, -84, 1], 0), (![25, -114, -86, 1], 0), (![13, -119, -87, 1], 0),
          (![7, -115, -88, 1], 0), (![16, -112, -72, 8], 0), (![32, -102, -84, 2], 0),
          (![11, -121, -87, 1], 0), (![12, -105, -88, 1], 0), (![5, -86, -86, 1], 0),
          (![7, -100, -88, 1], 0), (![1, -124, -87, 1], 0), (![12, -115, -88, 1], 0),
          (![24, -86, -84, 2], 0), (![16, -40, -72, 2], 0), (![36, -111, -81, 3], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block037_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code 37
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Witnesses :
    Fin 38 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block010Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block011Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block012Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block013Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block014Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block015Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block016Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block017Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block018Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block019Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block020Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block021Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block022Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block023Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block024Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block025Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block026Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block027Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block028Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block029Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block030Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block031Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block032Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block033Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block034Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block035Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block036Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block037Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative095_checked :
    ∀ b : Fin 38,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block010_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block011_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block012_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block013_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block014_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block015_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block016_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block017_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block018_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block019_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block020_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block021_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block022_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block023_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block024_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block025_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block026_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block027_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block028_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block029_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block030_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block031_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block032_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block033_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block034_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block035_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block036_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Block037_checked

/-- The checked finite certificate for representative 095. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative095 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative095_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative095Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative095_checked

/-- Escalation code for representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 3, 17)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![1, 3, 0, 1], 0), (![0, 5, 0, 1], 0), (![0, 0, 0, 2], 0),
          (![2, 6, 0, 2], 0), (![0, -1, -4, 1], 0), (![4, -1, -4, 1], 0),
          (![0, 0, 0, 3], 0), (![2, -4, -6, 1], 0), (![0, -3, -6, 1], 0),
          (![3, 9, 0, 3], 0), (![0, 10, 0, 2], 0), (![0, 0, 0, 4], 0),
          (![1, -11, -8, 1], 0), (![0, -13, -6, 1], 0), (![0, -11, -9, 1], 0),
          (![4, -11, -9, 1], 0), (![7, -7, -8, 1], 0), (![1, -13, -10, 1], 0),
          (![4, 12, 0, 4], 0), (![0, -2, -8, 2], 0), (![1, -7, -10, 1], 0),
          (![5, -15, -10, 1], 0), (![4, -13, -11, 1], 0), (![0, -17, -11, 1], 0),
          (![0, 15, 0, 3], 0), (![5, -5, -10, 1], 0), (![8, -2, -8, 2], 0),
          (![0, 0, 0, 6], 0), (![1, -3, -10, 1], 0), (![6, 1, -8, 1], 0),
          (![2, -18, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -19, -13, 1], 0), (![10, -5, -10, 1], 0), (![0, -19, -14, 1], 0),
          (![4, -8, -12, 2], 0), (![0, -6, -12, 2], 0), (![0, -21, -14, 1], 0),
          (![4, -21, -14, 1], 0), (![0, 0, 0, 7], 0), (![4, -20, -15, 1], 0),
          (![3, -23, -10, 1], 0), (![16, -7, -10, 1], 0), (![6, 18, 0, 6], 0),
          (![0, 20, 0, 4], 0), (![4, -17, -16, 1], 0), (![0, -3, -12, 3], 0),
          (![2, -14, -16, 1], 0), (![2, -20, -17, 1], 0), (![6, -25, -14, 1], 0),
          (![5, -13, -16, 1], 0), (![0, 0, 0, 8], 0), (![2, -22, -16, 2], 0),
          (![2, -11, -16, 1], 0), (![1, -19, -18, 1], 0), (![1, -24, -18, 1], 0),
          (![7, -25, -17, 1], 0), (![2, -17, -18, 1], 0), (![7, 21, 0, 7], 0),
          (![0, -26, -12, 2], 0), (![0, -22, -18, 2], 0), (![12, -3, -12, 3], 0),
          (![7, -9, -16, 1], 0), (![4, -26, -19, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 9], 0), (![2, -13, -18, 1], 0), (![3, -23, -20, 1], 0),
          (![8, -22, -18, 2], 0), (![14, -14, -16, 2], 0), (![6, -23, -20, 1], 0),
          (![6, -27, -20, 1], 0), (![1, -18, -20, 1], 0), (![0, -27, -21, 1], 0),
          (![1, -17, -20, 1], 0), (![10, -25, -20, 1], 0), (![2, -26, -20, 2], 0),
          (![8, 24, 0, 8], 0), (![12, -13, -18, 1], 0), (![8, -17, -20, 1], 0),
          (![6, -12, -18, 3], 0), (![9, -28, -21, 1], 0), (![6, -9, -18, 1], 0),
          (![0, -9, -18, 3], 0), (![0, -4, -16, 4], 0), (![2, -14, -20, 2], 0),
          (![3, -13, -20, 1], 0), (![10, -15, -20, 1], 0), (![3, -29, -23, 1], 0),
          (![3, -31, -23, 1], 0), (![16, -27, -20, 1], 0), (![7, -7, -18, 1], 0),
          (![10, -30, -20, 2], 0), (![8, -26, -22, 2], 0), (![0, -29, -24, 1], 0),
          (![4, -29, -24, 1], 0), (![7, -33, -23, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 11], 0), (![9, 27, 0, 9], 0), (![6, -25, -24, 1], 0),
          (![0, -34, -22, 2], 0), (![0, 30, 0, 6], 0), (![8, -25, -24, 1], 0),
          (![0, -21, -24, 1], 0), (![3, -33, -25, 1], 0), (![0, -35, -25, 1], 0),
          (![5, -21, -24, 1], 0), (![18, -33, -20, 1], 0), (![10, -10, -20, 2], 0),
          (![16, -4, -16, 4], 0), (![0, -33, -26, 1], 0), (![4, -33, -26, 1], 0),
          (![5, -32, -26, 1], 0), (![2, -36, -26, 1], 0), (![4, -27, -26, 1], 0),
          (![11, -39, -18, 1], 0), (![0, 0, 0, 12], 0), (![2, -6, -20, 2], 0),
          (![0, -41, -24, 1], 0), (![3, -33, -24, 3], 0), (![10, -28, -26, 1], 0),
          (![4, -16, -24, 1], 0), (![4, -23, -26, 1], 0), (![7, -39, -26, 1], 0),
          (![12, 2, -16, 2], 0), (![4, -36, -26, 2], 0), (![14, -19, -24, 1], 0),
          (![1, -31, -28, 1], 0), (![3, -36, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -38, -28, 1], 0), (![1, -29, -28, 1], 0), (![3, -39, -28, 1], 0),
          (![6, -38, -26, 2], 0), (![20, -10, -20, 2], 0), (![0, -39, -18, 3], 0),
          (![3, -41, -28, 1], 0), (![0, 0, 0, 13], 0), (![0, -33, -27, 3], 0),
          (![0, 35, 0, 7], 0), (![15, -23, -26, 1], 0), (![0, -38, -28, 2], 0),
          (![8, -16, -24, 4], 0), (![13, -31, -28, 1], 0), (![4, -17, -26, 1], 0),
          (![10, -36, -29, 1], 0), (![3, -38, -30, 1], 0), (![11, 33, 0, 11], 0),
          (![6, -37, -30, 1], 0), (![0, -12, -24, 4], 0), (![0, -42, -28, 2], 0),
          (![8, -37, -30, 1], 0), (![1, -43, -30, 1], 0), (![12, -33, -27, 3], 0),
          (![0, -38, -31, 1], 0), (![20, -23, -26, 1], 0), (![21, -21, -24, 3], 0),
          (![8, -42, -28, 2], 0), (![0, 0, 0, 14], 0), (![1, -27, -30, 1], 0),
          (![22, -39, -26, 1], 0), (![4, -43, -31, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![13, -32, -30, 1], 0), (![11, -43, -30, 1], 0), (![3, -47, -30, 1], 0),
          (![8, -40, -30, 2], 0), (![6, -46, -20, 2], 0), (![2, -35, -32, 1], 0),
          (![16, -33, -30, 1], 0), (![7, -40, -32, 1], 0), (![4, -47, -31, 1], 0),
          (![3, -39, -30, 3], 0), (![9, -25, -30, 1], 0), (![32, -14, -20, 2], 0),
          (![12, 36, 0, 12], 0), (![7, -45, -32, 1], 0), (![6, -23, -30, 1], 0),
          (![1, -44, -33, 1], 0), (![12, -46, -31, 1], 0), (![12, -35, -32, 1], 0),
          (![16, -27, -30, 1], 0), (![0, 40, 0, 8], 0), (![8, -34, -32, 2], 0),
          (![12, -45, -32, 1], 0), (![0, -41, -34, 1], 0), (![1, -40, -34, 1], 0),
          (![7, -47, -33, 1], 0), (![1, -45, -34, 1], 0), (![5, -53, -26, 1], 0),
          (![0, -6, -24, 6], 0), (![4, -28, -32, 2], 0), (![1, -35, -34, 1], 0),
          (![3, -21, -30, 3], 0), (![0, -34, -34, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 006 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block006Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -34, -34, 1], 0), (![2, -25, -32, 1], 0), (![5, -49, -34, 1], 0),
          (![4, -40, -34, 2], 0), (![12, -50, -28, 2], 0), (![7, -25, -32, 1], 0),
          (![11, -53, -30, 1], 0), (![3, -48, -35, 1], 0), (![8, -50, -34, 1], 0),
          (![4, -31, -34, 1], 0), (![13, 39, 0, 13], 0), (![10, -26, -32, 2], 0),
          (![0, 0, 0, 16], 0), (![15, -45, -30, 3], 0), (![5, -43, -36, 1], 0),
          (![0, -48, -36, 1], 0), (![12, -39, -33, 3], 0), (![2, -49, -36, 1], 0),
          (![16, -35, -34, 1], 0), (![4, -44, -32, 4], 0), (![4, -22, -32, 2], 0),
          (![2, -51, -36, 1], 0), (![10, -47, -36, 1], 0), (![0, -52, -36, 1], 0),
          (![4, -52, -36, 1], 0), (![7, -51, -36, 1], 0), (![9, -37, -36, 1], 0),
          (![2, -38, -36, 2], 0), (![2, -48, -36, 2], 0), (![12, -49, -36, 1], 0),
          (![0, -33, -36, 1], 0), (![0, -51, -33, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block006_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 6
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block006Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 007 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block007Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -45, -35, 1], 0), (![5, -33, -36, 1], 0), (![0, 45, 0, 9], 0),
          (![14, -50, -34, 2], 0), (![4, -34, -36, 2], 0), (![2, -43, -38, 1], 0),
          (![1, -51, -38, 1], 0), (![0, 0, 0, 17], 0), (![2, -52, -38, 1], 0),
          (![7, -43, -38, 1], 0), (![2, -53, -38, 1], 0), (![14, 42, 0, 14], 0),
          (![0, -52, -24, 4], 0), (![8, -41, -38, 1], 0), (![6, -39, -38, 1], 0),
          (![0, -49, -39, 1], 0), (![0, -51, -39, 1], 0), (![15, -15, -30, 3], 0),
          (![13, -49, -38, 1], 0), (![0, -44, -36, 4], 0), (![24, -6, -24, 6], 0),
          (![7, -37, -38, 1], 0), (![12, -53, -38, 1], 0), (![4, -54, -39, 1], 0),
          (![3, -55, -39, 1], 0), (![0, -27, -36, 1], 0), (![4, -27, -36, 1], 0),
          (![14, -18, -32, 2], 0), (![8, -52, -38, 2], 0), (![0, -45, -40, 1], 0),
          (![0, -7, -28, 7], 0), (![18, -44, -38, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block007_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 7
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block007Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 008 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block008Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -48, -40, 1], 0), (![0, -55, -40, 1], 0), (![4, -55, -40, 1], 0),
          (![0, 0, 0, 18], 0), (![4, -26, -36, 2], 0), (![6, -63, -30, 1], 0),
          (![3, -9, -30, 3], 0), (![0, -40, -40, 1], 0), (![0, -53, -41, 1], 0),
          (![6, -57, -40, 1], 0), (![11, -43, -40, 1], 0), (![6, -46, -40, 2], 0),
          (![16, -44, -36, 4], 0), (![22, -43, -38, 1], 0), (![13, -43, -40, 1], 0),
          (![0, -57, -41, 1], 0), (![4, -57, -41, 1], 0), (![1, -37, -40, 1], 0),
          (![1, -29, -38, 1], 0), (![28, -28, -32, 4], 0), (![12, -46, -40, 2], 0),
          (![18, 3, -24, 3], 0), (![2, -55, -42, 1], 0), (![1, -62, -40, 1], 0),
          (![6, -54, -39, 3], 0), (![0, -35, -40, 1], 0), (![2, -45, -42, 1], 0),
          (![12, -54, -40, 2], 0), (![2, -36, -40, 2], 0), (![11, -29, -38, 1], 0),
          (![7, -45, -42, 1], 0), (![7, -61, -41, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block008_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 8
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block008Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 009 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block009Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 19], 0), (![8, -63, -40, 1], 0), (![12, -55, -42, 1], 0),
          (![0, -54, -42, 2], 0), (![2, -34, -40, 2], 0), (![0, -65, -40, 1], 0),
          (![12, -45, -42, 1], 0), (![9, -57, -39, 3], 0), (![3, -59, -43, 1], 0),
          (![23, -59, -38, 1], 0), (![30, -15, -30, 3], 0), (![20, -50, -40, 2], 0),
          (![4, -52, -40, 4], 0), (![11, -33, -40, 1], 0), (![1, -55, -44, 1], 0),
          (![0, -56, -44, 1], 0), (![1, -50, -44, 1], 0), (![4, -51, -44, 1], 0),
          (![0, -59, -44, 1], 0), (![16, 48, 0, 16], 0), (![24, -26, -36, 2], 0),
          (![5, -59, -44, 1], 0), (![0, -61, -44, 1], 0), (![10, -54, -44, 1], 0),
          (![16, -56, -43, 1], 0), (![0, -57, -42, 3], 0), (![1, -45, -44, 1], 0),
          (![16, -34, -40, 2], 0), (![12, -24, -36, 6], 0), (![13, -55, -44, 1], 0),
          (![2, -35, -42, 1], 0), (![0, -64, -44, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block009_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 9
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block009Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 010 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block010Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -58, -45, 1], 0), (![28, -43, -40, 1], 0), (![1, -65, -44, 1], 0),
          (![18, -56, -42, 2], 0), (![12, -18, -36, 2], 0), (![11, -45, -44, 1], 0),
          (![1, -27, -40, 1], 0), (![3, -63, -45, 1], 0), (![10, -60, -45, 1], 0),
          (![13, -45, -44, 1], 0), (![5, -41, -44, 1], 0), (![0, -18, -36, 6], 0),
          (![0, -8, -32, 8], 0), (![28, -7, -28, 7], 0), (![0, -63, -42, 3], 0),
          (![0, -62, -46, 1], 0), (![4, -62, -46, 1], 0), (![0, -63, -46, 1], 0),
          (![0, 55, 0, 11], 0), (![4, -28, -40, 4], 0), (![6, -26, -40, 2], 0),
          (![4, -69, -44, 1], 0), (![7, -49, -46, 1], 0), (![5, -48, -46, 1], 0),
          (![8, -67, -45, 1], 0), (![4, -47, -46, 1], 0), (![17, 51, 0, 17], 0),
          (![20, -30, -40, 2], 0), (![6, -58, -46, 2], 0), (![12, -63, -42, 3], 0),
          (![5, -67, -46, 1], 0), (![7, -46, -46, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block010_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 10
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block010Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 011 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block011Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 21], 0), (![37, -37, -38, 1], 0), (![24, -59, -44, 1], 0),
          (![6, -62, -46, 2], 0), (![32, -54, -40, 2], 0), (![10, -67, -46, 1], 0),
          (![1, -59, -48, 1], 0), (![2, -58, -48, 1], 0), (![2, -62, -48, 1], 0),
          (![0, -75, -40, 1], 0), (![6, -61, -48, 1], 0), (![14, -14, -36, 2], 0),
          (![20, -60, -40, 4], 0), (![8, -61, -48, 1], 0), (![10, -43, -46, 1], 0),
          (![12, -60, -45, 3], 0), (![8, -64, -48, 1], 0), (![3, -51, -48, 1], 0),
          (![9, -69, -30, 3], 0), (![16, -52, -44, 4], 0), (![0, -58, -48, 2], 0),
          (![13, -59, -48, 1], 0), (![3, -49, -48, 1], 0), (![4, -61, -49, 1], 0),
          (![6, -60, -49, 1], 0), (![6, -49, -48, 1], 0), (![6, -69, -48, 1], 0),
          (![8, -58, -48, 2], 0), (![14, -66, -46, 2], 0), (![2, -47, -48, 1], 0),
          (![1, -71, -48, 1], 0), (![8, -65, -49, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block011_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 11
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block011Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 012 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block012Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -64, -49, 1], 0), (![48, -21, -30, 3], 0), (![18, -61, -48, 1], 0),
          (![0, 0, 0, 22], 0), (![18, 54, 0, 18], 0), (![1, -63, -50, 1], 0),
          (![0, -65, -50, 1], 0), (![3, -58, -50, 1], 0), (![0, -71, -49, 1], 0),
          (![5, -65, -50, 1], 0), (![0, -55, -50, 1], 0), (![12, -50, -48, 2], 0),
          (![0, -68, -44, 4], 0), (![5, -55, -50, 1], 0), (![2, -43, -48, 1], 0),
          (![6, -68, -50, 1], 0), (![0, -70, -50, 1], 0), (![18, -49, -48, 1], 0),
          (![6, -53, -50, 1], 0), (![0, 60, 0, 12], 0), (![16, -50, -48, 2], 0),
          (![8, -53, -50, 1], 0), (![12, -51, -48, 3], 0), (![0, -67, -51, 1], 0),
          (![0, -68, -51, 1], 0), (![1, -41, -48, 1], 0), (![1, -73, -50, 1], 0),
          (![0, -42, -48, 2], 0), (![6, -66, -50, 2], 0), (![16, -57, -50, 1], 0),
          (![8, -41, -48, 1], 0), (![7, -69, -51, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block012_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 12
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block012Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 013 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block013Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -64, -51, 1], 0), (![7, -79, -46, 1], 0), (![0, -75, -50, 1], 0),
          (![0, -70, -50, 2], 0), (![10, -42, -48, 2], 0), (![0, -9, -36, 9], 0),
          (![17, -43, -48, 1], 0), (![0, 0, 0, 23], 0), (![6, -42, -48, 3], 0),
          (![13, -73, -50, 1], 0), (![8, -47, -50, 1], 0), (![36, -66, -40, 2], 0),
          (![20, -20, -40, 4], 0), (![3, -77, -50, 1], 0), (![0, -45, -50, 1], 0),
          (![14, -28, -42, 7], 0), (![21, -68, -50, 1], 0), (![19, 57, 0, 19], 0),
          (![2, -37, -48, 1], 0), (![32, -8, -32, 8], 0), (![0, -66, -52, 2], 0),
          (![17, -79, -46, 1], 0), (![11, -77, -50, 1], 0), (![6, -60, -51, 3], 0),
          (![7, -67, -53, 1], 0), (![6, -81, -48, 1], 0), (![18, -75, -42, 3], 0),
          (![8, -66, -52, 2], 0), (![10, -64, -52, 2], 0), (![6, -43, -50, 1], 0),
          (![25, -55, -50, 1], 0), (![8, -71, -53, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block013_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 13
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block013Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 014 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block014Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -74, -53, 1], 0), (![19, -75, -50, 1], 0), (![0, -21, -42, 7], 0),
          (![4, -72, -52, 2], 0), (![8, -54, -52, 2], 0), (![0, -69, -54, 1], 0),
          (![4, -69, -54, 1], 0), (![3, -70, -54, 1], 0), (![15, -77, -51, 1], 0),
          (![15, -39, -48, 3], 0), (![5, -61, -54, 1], 0), (![22, -78, -36, 2], 0),
          (![0, 0, 0, 24], 0), (![19, -45, -50, 1], 0), (![5, -59, -54, 1], 0),
          (![4, -74, -54, 1], 0), (![11, -70, -54, 1], 0), (![3, -75, -54, 1], 0),
          (![13, -65, -54, 1], 0), (![4, -12, -40, 4], 0), (![0, -82, -48, 2], 0),
          (![10, -59, -54, 1], 0), (![25, -75, -50, 1], 0), (![4, -70, -55, 1], 0),
          (![3, -72, -55, 1], 0), (![0, 65, 0, 13], 0), (![11, -75, -54, 1], 0),
          (![6, -66, -48, 6], 0), (![20, -56, -52, 2], 0), (![14, -59, -54, 1], 0),
          (![6, -33, -48, 3], 0), (![4, -75, -55, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block014_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 14
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block014Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 015 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block015Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![15, -74, -54, 1], 0), (![5, -85, -50, 1], 0), (![11, -55, -54, 1], 0),
          (![8, -32, -48, 2], 0), (![8, -46, -52, 2], 0), (![9, -79, -54, 1], 0),
          (![2, -71, -56, 1], 0), (![0, -72, -56, 1], 0), (![4, -72, -56, 1], 0),
          (![0, -51, -54, 1], 0), (![0, -63, -56, 1], 0), (![14, -78, -52, 2], 0),
          (![24, 4, -32, 4], 0), (![3, -57, -54, 3], 0), (![10, -67, -56, 1], 0),
          (![5, -62, -56, 1], 0), (![3, -72, -54, 3], 0), (![10, -73, -56, 1], 0),
          (![5, -77, -56, 1], 0), (![8, -72, -52, 4], 0), (![28, -38, -48, 2], 0),
          (![2, -59, -56, 1], 0), (![2, -79, -56, 1], 0), (![2, -70, -57, 1], 0),
          (![15, -68, -56, 1], 0), (![7, -59, -56, 1], 0), (![7, -79, -56, 1], 0),
          (![2, -62, -56, 2], 0), (![6, -72, -56, 2], 0), (![4, -57, -56, 1], 0),
          (![17, -71, -56, 1], 0), (![21, -75, -51, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block015_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 15
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block015Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 016 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block016Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -58, -56, 1], 0), (![12, -59, -56, 1], 0), (![6, -51, -54, 3], 0),
          (![4, -76, -56, 2], 0), (![2, -58, -56, 2], 0), (![19, -81, -54, 1], 0),
          (![19, -73, -56, 1], 0), (![2, -80, -57, 1], 0), (![2, -72, -58, 1], 0),
          (![1, -69, -58, 1], 0), (![13, -85, -54, 1], 0), (![6, -78, -56, 2], 0),
          (![12, -76, -52, 4], 0), (![7, -73, -58, 1], 0), (![8, -69, -58, 1], 0),
          (![6, -76, -58, 1], 0), (![1, -64, -58, 1], 0), (![21, 63, 0, 21], 0),
          (![3, -79, -58, 1], 0), (![40, -20, -40, 4], 0), (![0, -78, -36, 6], 0),
          (![6, -79, -58, 1], 0), (![13, -71, -58, 1], 0), (![11, -66, -58, 1], 0),
          (![3, -88, -55, 1], 0), (![1, -61, -58, 1], 0), (![6, -81, -58, 1], 0),
          (![6, -82, -56, 2], 0), (![0, 0, 0, 26], 0), (![8, -81, -58, 1], 0),
          (![2, -83, -58, 1], 0), (![7, -82, -58, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block016_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 16
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block016Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 017 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block017Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -79, -59, 1], 0), (![3, -59, -58, 1], 0), (![7, -83, -58, 1], 0),
          (![0, -66, -54, 6], 0), (![0, 70, 0, 14], 0), (![44, -65, -50, 1], 0),
          (![36, -9, -36, 9], 0), (![4, -81, -59, 1], 0), (![8, -80, -59, 1], 0),
          (![2, -57, -58, 1], 0), (![11, -59, -58, 1], 0), (![30, -46, -52, 2], 0),
          (![0, -76, -56, 4], 0), (![3, -73, -60, 1], 0), (![3, -77, -60, 1], 0),
          (![1, -78, -60, 1], 0), (![5, -70, -60, 1], 0), (![6, -77, -60, 1], 0),
          (![18, -81, -58, 1], 0), (![16, -32, -48, 8], 0), (![26, -62, -56, 2], 0),
          (![21, -27, -48, 3], 0), (![6, -67, -60, 1], 0), (![1, -82, -60, 1], 0),
          (![12, -78, -57, 3], 0), (![8, -67, -60, 1], 0), (![3, -83, -60, 1], 0),
          (![8, -34, -52, 2], 0), (![20, -72, -58, 2], 0), (![6, -83, -60, 1], 0),
          (![1, -63, -60, 1], 0), (![0, -77, -61, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block017_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 17
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block017Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 018 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block018Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -77, -61, 1], 0), (![10, -65, -60, 1], 0), (![5, -85, -60, 1], 0),
          (![6, -76, -60, 2], 0), (![22, 66, 0, 22], 0), (![11, -89, -58, 1], 0),
          (![1, -91, -58, 1], 0), (![0, 0, 0, 27], 0), (![0, -83, -61, 1], 0),
          (![3, -87, -60, 1], 0), (![6, -39, -54, 3], 0), (![12, -74, -60, 2], 0),
          (![0, -24, -48, 8], 0), (![13, -63, -60, 1], 0), (![18, -67, -60, 1], 0),
          (![10, -82, -61, 1], 0), (![12, -81, -61, 1], 0), (![14, -85, -60, 1], 0),
          (![11, -87, -60, 1], 0), (![0, -84, -56, 4], 0), (![16, -74, -60, 2], 0),
          (![18, -83, -60, 1], 0), (![13, -87, -60, 1], 0), (![4, -87, -61, 1], 0),
          (![5, -90, -60, 1], 0), (![9, -69, -60, 3], 0), (![6, -49, -58, 1], 0),
          (![2, -86, -60, 2], 0), (![24, -66, -54, 6], 0), (![8, -49, -58, 1], 0),
          (![8, -57, -60, 1], 0), (![10, -90, -60, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block018_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 18
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block018Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 019 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block019Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -88, -61, 1], 0), (![28, -59, -58, 1], 0), (![33, -69, -58, 1], 0),
          (![0, -76, -62, 2], 0), (![40, -46, -52, 2], 0), (![18, -51, -58, 1], 0),
          (![5, -55, -60, 1], 0), (![3, -81, -63, 1], 0), (![7, -78, -63, 1], 0),
          (![40, -67, -56, 1], 0), (![6, -93, -60, 1], 0), (![42, -42, -48, 6], 0),
          (![16, -84, -56, 4], 0), (![8, -93, -60, 1], 0), (![18, -69, -60, 3], 0),
          (![11, -79, -63, 1], 0), (![3, -86, -63, 1], 0), (![1, -53, -60, 1], 0),
          (![2, -97, -58, 1], 0), (![0, 0, 0, 28], 0), (![2, -54, -60, 2], 0),
          (![0, -11, -44, 11], 0), (![5, -95, -60, 1], 0), (![7, -87, -63, 1], 0),
          (![0, -76, -64, 1], 0), (![4, -79, -64, 1], 0), (![23, 69, 0, 23], 0),
          (![44, -78, -52, 2], 0), (![8, -86, -62, 2], 0), (![18, -81, -60, 3], 0),
          (![3, -85, -64, 1], 0), (![8, -89, -63, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block019_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 19
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block019Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 020 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block020Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -54, -60, 3], 0), (![0, -71, -64, 1], 0), (![4, -71, -64, 1], 0),
          (![26, -64, -60, 2], 0), (![22, -86, -60, 2], 0), (![14, -95, -60, 1], 0),
          (![7, -77, -56, 7], 0), (![6, -70, -64, 1], 0), (![10, -86, -64, 1], 0),
          (![5, -69, -64, 1], 0), (![5, -89, -64, 1], 0), (![6, -94, -60, 2], 0),
          (![16, -80, -60, 4], 0), (![11, -97, -60, 1], 0), (![22, -47, -58, 1], 0),
          (![0, -81, -63, 3], 0), (![4, -85, -65, 1], 0), (![4, -91, -64, 1], 0),
          (![3, -51, -60, 3], 0), (![12, -92, -40, 4], 0), (![4, -70, -64, 2], 0),
          (![18, -75, -64, 1], 0), (![3, -65, -64, 1], 0), (![11, -83, -65, 1], 0),
          (![6, -88, -65, 1], 0), (![6, -65, -64, 1], 0), (![1, -41, -58, 1], 0),
          (![32, -66, -60, 2], 0), (![14, -80, -64, 2], 0), (![23, -53, -60, 1], 0),
          (![21, -75, -64, 1], 0), (![0, -82, -66, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block020_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 20
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block020Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 021 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block021Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 29], 0), (![30, -75, -60, 3], 0), (![3, -95, -64, 1], 0),
          (![8, -94, -62, 2], 0), (![6, -78, -60, 6], 0), (![6, -95, -64, 1], 0),
          (![5, -87, -66, 1], 0), (![7, -86, -66, 1], 0), (![5, -88, -66, 1], 0),
          (![2, -89, -66, 1], 0), (![10, -77, -66, 1], 0), (![18, -50, -60, 2], 0),
          (![64, -28, -40, 4], 0), (![7, -89, -66, 1], 0), (![2, -91, -66, 1], 0),
          (![5, -72, -66, 1], 0), (![4, -95, -65, 1], 0), (![9, -73, -66, 1], 0),
          (![7, -91, -66, 1], 0), (![24, 72, 0, 24], 0), (![14, -90, -64, 2], 0),
          (![0, -93, -66, 1], 0), (![36, -39, -54, 3], 0), (![14, -88, -66, 1], 0),
          (![7, -85, -67, 1], 0), (![0, -99, -64, 1], 0), (![12, -91, -66, 1], 0),
          (![12, -46, -60, 2], 0), (![2, -88, -66, 2], 0), (![15, -73, -66, 1], 0),
          (![10, -59, -64, 1], 0), (![19, -78, -66, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block021_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 21
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block021Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 022 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block022Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -90, -67, 1], 0), (![4, -67, -66, 1], 0), (![19, -87, -66, 1], 0),
          (![24, -92, -62, 2], 0), (![24, -70, -64, 2], 0), (![24, -51, -60, 3], 0),
          (![0, -97, -66, 1], 0), (![21, -92, -65, 1], 0), (![18, -36, -54, 9], 0),
          (![1, -81, -68, 1], 0), (![5, -105, -60, 1], 0), (![32, -54, -60, 2], 0),
          (![0, 80, 0, 16], 0), (![3, -89, -68, 1], 0), (![6, -79, -68, 1], 0),
          (![7, -88, -68, 1], 0), (![7, -95, -67, 1], 0), (![3, -91, -68, 1], 0),
          (![15, -67, -66, 1], 0), (![16, -68, -64, 4], 0), (![24, -90, -64, 2], 0),
          (![0, -91, -42, 7], 0), (![11, -89, -68, 1], 0), (![27, -84, -63, 3], 0),
          (![1, -94, -68, 1], 0), (![14, -105, -60, 1], 0), (![18, -27, -54, 3], 0),
          (![0, -82, -68, 2], 0), (![2, -80, -68, 2], 0), (![10, -63, -66, 1], 0),
          (![7, -73, -68, 1], 0), (![0, -89, -69, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block022_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 22
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block022Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 023 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block023Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -90, -69, 1], 0), (![16, -79, -68, 1], 0), (![3, -71, -68, 1], 0),
          (![14, -94, -66, 2], 0), (![2, -90, -68, 2], 0), (![6, -71, -68, 1], 0),
          (![12, -73, -68, 1], 0), (![11, -85, -69, 1], 0), (![0, -77, -63, 7], 0),
          (![0, -27, -54, 9], 0), (![1, -69, -68, 1], 0), (![10, -106, -52, 2], 0),
          (![0, -12, -48, 12], 0), (![1, -99, -68, 1], 0), (![2, -59, -66, 1], 0),
          (![13, -90, -69, 1], 0), (![9, -94, -69, 1], 0), (![21, -89, -68, 1], 0),
          (![3, -87, -70, 1], 0), (![8, -56, -64, 4], 0), (![2, -70, -68, 2], 0),
          (![6, -87, -70, 1], 0), (![6, -83, -70, 1], 0), (![1, -92, -70, 1], 0),
          (![10, -96, -69, 1], 0), (![1, -93, -70, 1], 0), (![10, -85, -70, 1], 0),
          (![6, -42, -60, 6], 0), (![0, -68, -68, 2], 0), (![8, -101, -68, 1], 0),
          (![9, -39, -60, 3], 0), (![9, -80, -70, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block023_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 23
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block023Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 024 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block024Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 31], 0), (![12, -67, -68, 1], 0), (![6, -77, -70, 1], 0),
          (![8, -68, -68, 2], 0), (![4, -50, -64, 2], 0), (![3, -97, -70, 1], 0),
          (![10, -95, -70, 1], 0), (![0, -88, -71, 1], 0), (![4, -88, -71, 1], 0),
          (![16, -83, -70, 1], 0), (![4, -107, -66, 1], 0), (![10, -98, -68, 2], 0),
          (![8, -80, -68, 4], 0), (![30, -45, -60, 3], 0), (![3, -73, -70, 1], 0),
          (![13, -100, -69, 1], 0), (![9, -87, -69, 3], 0), (![6, -73, -70, 1], 0),
          (![13, -97, -70, 1], 0), (![24, -100, -56, 4], 0), (![14, -50, -64, 2], 0),
          (![16, -77, -70, 1], 0), (![14, -75, -70, 1], 0), (![4, -97, -71, 1], 0),
          (![0, -98, -71, 1], 0), (![15, -75, -70, 1], 0), (![18, -77, -70, 1], 0),
          (![22, -106, -60, 2], 0), (![6, -96, -70, 2], 0), (![22, -67, -68, 1], 0),
          (![1, -103, -70, 1], 0), (![9, -93, -69, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block024_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 24
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block024Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 025 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block025Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -99, -71, 1], 0), (![5, -53, -66, 1], 0), (![48, -81, -60, 3], 0),
          (![16, -100, -68, 2], 0), (![8, -62, -68, 2], 0), (![23, -93, -70, 1], 0),
          (![12, -109, -66, 1], 0), (![1, -68, -70, 1], 0), (![0, -102, -71, 1], 0),
          (![0, 85, 0, 17], 0), (![3, -59, -68, 1], 0), (![26, 78, 0, 26], 0),
          (![20, -52, -64, 4], 0), (![1, -67, -70, 1], 0), (![3, -109, -68, 1], 0),
          (![4, -103, -71, 1], 0), (![12, -101, -71, 1], 0), (![21, -21, -54, 3], 0),
          (![8, -67, -70, 1], 0), (![0, 0, 0, 32], 0), (![30, -90, -60, 6], 0),
          (![22, -63, -68, 1], 0), (![44, -11, -44, 11], 0), (![28, -77, -63, 7], 0),
          (![1, -96, -73, 1], 0), (![12, -111, -66, 1], 0), (![14, -105, -70, 1], 0),
          (![10, -86, -72, 2], 0), (![0, -96, -72, 2], 0), (![15, -105, -70, 1], 0),
          (![1, -111, -68, 1], 0), (![7, -97, -73, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block025_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 25
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block025Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 026 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block026Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -99, -73, 1], 0), (![9, -65, -70, 1], 0), (![10, -65, -70, 1], 0),
          (![24, -78, -66, 6], 0), (![4, -98, -72, 2], 0), (![13, -107, -70, 1], 0),
          (![0, -87, -72, 3], 0), (![3, -101, -73, 1], 0), (![16, -91, -73, 1], 0),
          (![0, -91, -74, 1], 0), (![49, -49, -56, 7], 0), (![32, -70, -68, 2], 0),
          (![8, -88, -64, 8], 0), (![15, -65, -70, 1], 0), (![6, -95, -74, 1], 0),
          (![4, -86, -74, 1], 0), (![11, -101, -73, 1], 0), (![8, -95, -74, 1], 0),
          (![0, -99, -74, 1], 0), (![8, -44, -64, 4], 0), (![4, -102, -72, 2], 0),
          (![12, -87, -72, 3], 0), (![13, -63, -70, 1], 0), (![15, -107, -71, 1], 0),
          (![21, -99, -69, 3], 0), (![23, -67, -70, 1], 0), (![5, -101, -74, 1], 0),
          (![20, -94, -72, 2], 0), (![0, -104, -72, 2], 0), (![15, -89, -74, 1], 0),
          (![19, -113, -66, 1], 0), (![16, -90, -74, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block026_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 26
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block026Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 027 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block027Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -95, -75, 1], 0), (![0, -79, -74, 1], 0), (![4, -79, -74, 1], 0),
          (![8, -104, -72, 2], 0), (![14, -102, -72, 2], 0), (![16, -85, -74, 1], 0),
          (![18, -95, -74, 1], 0), (![0, 0, 0, 33], 0), (![0, -100, -75, 1], 0),
          (![14, -101, -74, 1], 0), (![27, 81, 0, 27], 0), (![18, -74, -72, 2], 0),
          (![4, -76, -72, 4], 0), (![8, -105, -74, 1], 0), (![0, -13, -52, 13], 0),
          (![3, -102, -75, 1], 0), (![5, -76, -74, 1], 0), (![19, -99, -74, 1], 0),
          (![13, -113, -70, 1], 0), (![4, -96, -72, 4], 0), (![24, -98, -72, 2], 0),
          (![40, -85, -70, 1], 0), (![0, -93, -76, 1], 0), (![0, -92, -76, 1], 0),
          (![4, -92, -76, 1], 0), (![18, -75, -72, 3], 0), (![2, -89, -76, 1], 0),
          (![0, -66, -72, 2], 0), (![0, -102, -66, 6], 0), (![4, -109, -74, 1], 0),
          (![7, -89, -76, 1], 0), (![19, -95, -75, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block027_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 27
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block027Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 028 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block028Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![2, -86, -76, 1], 0), (![10, -97, -76, 1], 0), (![9, -109, -74, 1], 0),
          (![38, -90, -70, 2], 0), (![10, -66, -72, 2], 0), (![9, -87, -76, 1], 0),
          (![5, -103, -76, 1], 0), (![3, -108, -75, 1], 0), (![9, -102, -76, 1], 0),
          (![0, -83, -76, 1], 0), (![4, -83, -76, 1], 0), (![0, 90, 0, 18], 0),
          (![28, -100, -68, 4], 0), (![10, -103, -76, 1], 0), (![24, -75, -72, 3], 0),
          (![2, -106, -76, 1], 0), (![0, -110, -75, 1], 0), (![2, -81, -76, 1], 0),
          (![0, -107, -76, 1], 0), (![8, -68, -72, 4], 0), (![4, -86, -76, 2], 0),
          (![5, -107, -76, 1], 0), (![19, -97, -76, 1], 0), (![0, -108, -76, 1], 0),
          (![4, -108, -76, 1], 0), (![7, -91, -70, 7], 0), (![5, -69, -74, 1], 0),
          (![2, -102, -76, 2], 0), (![0, 0, 0, 34], 0), (![0, -63, -72, 3], 0),
          (![31, -85, -74, 1], 0), (![22, -94, -76, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block028_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 28
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block028Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 029 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block029Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![9, -99, -75, 3], 0), (![10, -69, -74, 1], 0), (![19, -103, -76, 1], 0),
          (![4, -104, -76, 2], 0), (![14, -86, -76, 2], 0), (![4, -77, -76, 1], 0),
          (![1, -99, -78, 1], 0), (![3, -94, -78, 1], 0), (![2, -92, -78, 1], 0),
          (![1, -101, -78, 1], 0), (![3, -91, -78, 1], 0), (![4, -106, -76, 2], 0),
          (![28, 84, 0, 28], 0), (![2, -103, -78, 1], 0), (![3, -89, -78, 1], 0),
          (![0, -105, -75, 3], 0), (![2, -88, -78, 1], 0), (![6, -89, -78, 1], 0),
          (![15, -63, -72, 3], 0), (![0, -104, -48, 8], 0), (![16, -82, -76, 2], 0),
          (![13, -99, -78, 1], 0), (![15, -77, -76, 1], 0), (![3, -86, -78, 1], 0),
          (![2, -114, -76, 1], 0), (![12, -103, -78, 1], 0), (![10, -113, -76, 1], 0),
          (![12, -78, -76, 2], 0), (![0, -98, -78, 2], 0), (![4, -73, -76, 1], 0),
          (![16, -101, -78, 1], 0), (![0, -101, -79, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block029_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 29
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block029Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 030 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block030Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![4, -101, -79, 1], 0), (![54, -99, -60, 3], 0), (![6, -109, -78, 1], 0),
          (![0, -102, -78, 2], 0), (![30, -30, -60, 6], 0), (![8, -109, -78, 1], 0),
          (![25, -107, -76, 1], 0), (![3, -105, -79, 1], 0), (![0, -106, -79, 1], 0),
          (![3, -111, -78, 1], 0), (![1, -81, -78, 1], 0), (![26, -98, -76, 2], 0),
          (![0, -88, -72, 8], 0), (![0, -117, -76, 1], 0), (![21, -91, -78, 1], 0),
          (![19, -115, -75, 1], 0), (![11, -105, -79, 1], 0), (![52, -67, -68, 1], 0),
          (![2, -113, -78, 1], 0), (![48, -12, -48, 12], 0), (![14, -74, -76, 2], 0),
          (![1, -79, -78, 1], 0), (![0, -99, -78, 3], 0), (![1, -102, -80, 1], 0),
          (![6, -98, -80, 1], 0), (![3, -103, -80, 1], 0), (![1, -93, -80, 1], 0),
          (![24, -106, -76, 2], 0), (![8, -108, -78, 2], 0), (![4, -105, -80, 1], 0),
          (![9, -95, -80, 1], 0), (![20, -99, -79, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block030_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 30
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block030Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 031 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block031Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![11, -110, -79, 1], 0), (![3, -107, -80, 1], 0), (![9, -105, -80, 1], 0),
          (![6, -110, -78, 2], 0), (![0, -54, -72, 2], 0), (![12, -99, -78, 3], 0),
          (![13, -103, -80, 1], 0), (![11, -92, -80, 1], 0), (![15, -96, -78, 3], 0),
          (![13, -93, -80, 1], 0), (![11, -107, -80, 1], 0), (![8, -54, -72, 2], 0),
          (![28, -36, -64, 4], 0), (![12, -77, -78, 1], 0), (![6, -87, -80, 1], 0),
          (![0, -103, -81, 1], 0), (![2, -104, -81, 1], 0), (![29, 87, 0, 29], 0),
          (![0, 95, 0, 19], 0), (![16, -104, -76, 4], 0), (![0, -90, -80, 2], 0),
          (![4, -85, -80, 1], 0), (![3, -113, -80, 1], 0), (![6, -108, -78, 3], 0),
          (![16, -108, -80, 1], 0), (![6, -113, -80, 1], 0), (![12, -81, -78, 3], 0),
          (![0, -14, -56, 14], 0), (![36, -88, -76, 2], 0), (![1, -83, -80, 1], 0),
          (![40, -109, -74, 1], 0), (![7, -109, -81, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block031_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 31
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block031Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 032 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block032Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![10, -108, -81, 1], 0), (![4, -115, -80, 1], 0), (![8, -83, -80, 1], 0),
          (![16, -96, -80, 2], 0), (![0, -110, -80, 2], 0), (![21, -107, -80, 1], 0),
          (![9, -115, -80, 1], 0), (![2, -100, -82, 1], 0), (![0, -113, -81, 1], 0),
          (![33, -117, -54, 3], 0), (![1, -117, -80, 1], 0), (![8, -110, -80, 2], 0),
          (![0, 0, 0, 36], 0), (![2, -95, -82, 1], 0), (![7, -49, -70, 7], 0),
          (![4, -80, -80, 1], 0), (![20, -103, -81, 1], 0), (![7, -95, -82, 1], 0),
          (![15, -115, -80, 1], 0), (![8, -52, -72, 4], 0), (![12, -126, -60, 2], 0),
          (![12, -105, -82, 1], 0), (![28, -97, -80, 1], 0), (![7, -110, -82, 1], 0),
          (![22, -104, -81, 1], 0), (![12, -95, -82, 1], 0), (![21, -113, -80, 1], 0),
          (![6, -18, -60, 6], 0), (![0, -80, -80, 2], 0), (![29, -95, -80, 1], 0),
          (![0, -123, -72, 3], 0), (![7, -90, -82, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block032_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 32
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block032Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 033 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block033Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -104, -83, 1], 0), (![17, -105, -82, 1], 0), (![18, -121, -78, 1], 0),
          (![0, -106, -82, 2], 0), (![12, -114, -80, 2], 0), (![2, -115, -82, 1], 0),
          (![8, -77, -80, 1], 0), (![3, -109, -83, 1], 0), (![22, -44, -66, 11], 0),
          (![7, -115, -82, 1], 0), (![13, -69, -78, 1], 0), (![22, -86, -80, 2], 0),
          (![12, -92, -80, 4], 0), (![9, -99, -72, 9], 0), (![2, -67, -78, 1], 0),
          (![12, -107, -83, 1], 0), (![30, -84, -78, 3], 0), (![2, -85, -82, 1], 0),
          (![7, -67, -78, 1], 0), (![32, -88, -72, 8], 0), (![44, -86, -76, 2], 0),
          (![7, -85, -82, 1], 0), (![6, -123, -80, 1], 0), (![16, -106, -83, 1], 0),
          (![0, -104, -84, 1], 0), (![1, -105, -84, 1], 0), (![31, -87, -80, 1], 0),
          (![26, -86, -80, 2], 0), (![0, -114, -82, 2], 0), (![0, -109, -84, 1], 0),
          (![4, -109, -84, 1], 0), (![12, -48, -72, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block033_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 33
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block033Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 034 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block034Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![8, -100, -84, 1], 0), (![0, -111, -84, 1], 0), (![12, -69, -78, 3], 0),
          (![8, -114, -82, 2], 0), (![2, -74, -80, 2], 0), (![1, -95, -84, 1], 0),
          (![17, -67, -78, 1], 0), (![0, 0, 0, 37], 0), (![3, -72, -80, 1], 0),
          (![17, -85, -82, 1], 0), (![8, -95, -84, 1], 0), (![2, -58, -76, 2], 0),
          (![56, -56, -64, 8], 0), (![1, -115, -84, 1], 0), (![16, -105, -84, 1], 0),
          (![9, -94, -84, 1], 0), (![0, -116, -84, 1], 0), (![21, -117, -78, 3], 0),
          (![0, -91, -84, 1], 0), (![24, -92, -80, 4], 0), (![36, 6, -48, 6], 0),
          (![5, -91, -84, 1], 0), (![15, -125, -80, 1], 0), (![6, -108, -85, 1], 0),
          (![5, -110, -85, 1], 0), (![0, -33, -66, 11], 0), (![16, -95, -84, 1], 0),
          (![4, -110, -84, 2], 0), (![2, -124, -80, 2], 0), (![35, -105, -70, 7], 0),
          (![20, -109, -84, 1], 0), (![10, -110, -85, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block034_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 34
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block034Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 035 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block035Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -96, -84, 1], 0), (![2, -125, -82, 1], 0), (![9, -89, -84, 1], 0),
          (![12, -108, -78, 6], 0), (![0, -70, -80, 2], 0), (![9, -119, -84, 1], 0),
          (![42, -57, -72, 3], 0), (![11, -113, -85, 1], 0), (![13, -112, -85, 1], 0),
          (![42, -69, -76, 1], 0), (![5, -121, -84, 1], 0), (![4, -90, -84, 2], 0),
          (![24, -108, -80, 4], 0), (![24, -109, -84, 1], 0), (![5, -107, -86, 1], 0),
          (![0, -102, -86, 1], 0), (![28, -91, -77, 7], 0), (![2, -101, -86, 1], 0),
          (![35, -63, -76, 1], 0), (![4, -72, -80, 4], 0), (![22, -58, -76, 2], 0),
          (![3, -93, -84, 3], 0), (![10, -103, -86, 1], 0), (![0, -98, -86, 1], 0),
          (![9, -108, -84, 3], 0), (![7, -99, -86, 1], 0), (![9, -113, -86, 1], 0),
          (![14, -90, -84, 2], 0), (![14, -122, -82, 2], 0), (![52, -13, -52, 13], 0),
          (![0, -117, -86, 1], 0), (![10, -120, -85, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block035_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 35
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block035Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 036 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block036Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![1, -122, -85, 1], 0), (![31, 93, 0, 31], 0), (![10, -97, -86, 1], 0),
          (![0, 0, 0, 38], 0), (![16, -126, -80, 2], 0), (![26, -115, -84, 1], 0),
          (![2, -119, -86, 1], 0), (![6, -114, -84, 3], 0), (![7, -94, -86, 1], 0),
          (![17, -101, -86, 1], 0), (![3, -87, -84, 3], 0), (![24, -110, -84, 2], 0),
          (![0, -108, -84, 4], 0), (![15, -97, -86, 1], 0), (![31, -73, -80, 1], 0),
          (![5, -92, -86, 1], 0), (![12, -94, -86, 1], 0), (![10, -93, -86, 1], 0),
          (![12, -119, -86, 1], 0), (![4, -68, -80, 4], 0), (![0, -130, -80, 2], 0),
          (![20, -113, -86, 1], 0), (![16, -125, -84, 1], 0), (![28, -121, -83, 1], 0),
          (![20, -98, -86, 1], 0), (![9, -117, -84, 3], 0), (![4, -123, -86, 1], 0),
          (![24, -90, -84, 2], 0), (![18, -114, -78, 6], 0), (![19, -117, -86, 1], 0),
          (![17, -119, -86, 1], 0), (![2, -124, -86, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block036_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 36
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block036Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 037 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block037Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![19, -118, -86, 1], 0), (![1, -109, -88, 1], 0), (![3, -111, -88, 1], 0),
          (![6, -118, -86, 2], 0), (![46, -118, -76, 2], 0), (![6, -111, -88, 1], 0),
          (![2, -103, -88, 1], 0), (![7, -112, -88, 1], 0), (![2, -102, -88, 1], 0),
          (![4, -87, -86, 1], 0), (![1, -101, -88, 1], 0), (![60, -30, -60, 6], 0),
          (![40, -100, -80, 4], 0), (![27, -101, -86, 1], 0), (![0, -117, -54, 9], 0),
          (![2, -118, -88, 1], 0), (![13, -106, -88, 1], 0), (![3, -99, -88, 1], 0),
          (![3, -119, -88, 1], 0), (![8, -104, -80, 8], 0), (![22, -66, -80, 2], 0),
          (![6, -119, -88, 1], 0), (![16, -109, -88, 1], 0), (![12, -126, -86, 1], 0),
          (![5, -130, -85, 1], 0), (![1, -121, -88, 1], 0), (![11, -99, -88, 1], 0),
          (![2, -110, -88, 2], 0), (![0, -112, -88, 2], 0), (![9, -123, -84, 3], 0),
          (![8, -121, -88, 1], 0), (![0, -119, -77, 7], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block037_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 37
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block037Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 038 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block038Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 39], 0), (![7, -135, -82, 1], 0), (![0, -83, -86, 1], 0),
          (![2, -100, -88, 2], 0), (![8, -102, -88, 2], 0), (![5, -83, -86, 1], 0),
          (![21, -111, -88, 1], 0), (![10, -114, -89, 1], 0), (![0, -119, -89, 1], 0),
          (![2, -93, -88, 1], 0), (![24, -79, -84, 1], 0), (![0, -118, -88, 2], 0),
          (![32, 96, 0, 32], 0), (![7, -93, -88, 1], 0), (![16, -121, -88, 1], 0),
          (![0, -99, -81, 9], 0), (![4, -121, -89, 1], 0), (![35, -107, -86, 1], 0),
          (![0, 105, 0, 21], 0), (![48, -52, -72, 4], 0), (![10, -118, -88, 2], 0),
          (![12, -93, -88, 1], 0), (![2, -127, -88, 1], 0), (![0, -110, -90, 1], 0),
          (![1, -108, -90, 1], 0), (![0, -115, -90, 1], 0), (![3, -107, -90, 1], 0),
          (![0, -122, -88, 2], 0), (![20, -108, -88, 2], 0), (![0, -105, -90, 1], 0),
          (![4, -105, -90, 1], 0), (![3, -118, -90, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block038_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 38
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block038Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 039 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block039Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -125, -89, 1], 0), (![45, -69, -78, 3], 0), (![3, -103, -90, 1], 0),
          (![32, -112, -86, 2], 0), (![0, -114, -84, 6], 0), (![6, -103, -90, 1], 0),
          (![11, -117, -90, 1], 0), (![13, -108, -90, 1], 0), (![11, -118, -90, 1], 0),
          (![16, -91, -88, 1], 0), (![13, -117, -90, 1], 0), (![2, -90, -88, 2], 0),
          (![32, -68, -80, 4], 0), (![1, -123, -90, 1], 0), (![17, -127, -88, 1], 0),
          (![8, -122, -90, 1], 0), (![20, -121, -89, 1], 0), (![3, -131, -88, 1], 0),
          (![8, -123, -90, 1], 0), (![24, -48, -72, 12], 0), (![26, -110, -88, 2], 0),
          (![0, -125, -90, 1], 0), (![39, -93, -84, 3], 0), (![0, -118, -91, 1], 0),
          (![4, -118, -91, 1], 0), (![12, -87, -88, 1], 0), (![6, -97, -90, 1], 0),
          (![4, -70, -84, 2], 0), (![0, -128, -88, 2], 0), (![8, -97, -90, 1], 0),
          (![1, -127, -90, 1], 0), (![12, -114, -91, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block039_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 39
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block039Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 040 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block040Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, -122, -91, 1], 0), (![0, -95, -90, 1], 0), (![4, -95, -90, 1], 0),
          (![12, -116, -90, 2], 0), (![56, -86, -80, 2], 0), (![12, -51, -78, 3], 0),
          (![21, -103, -90, 1], 0), (![6, -128, -90, 1], 0), (![30, -108, -87, 3], 0),
          (![11, -127, -90, 1], 0), (![9, -137, -86, 1], 0), (![2, -130, -88, 2], 0),
          (![36, -112, -84, 4], 0), (![3, -93, -90, 1], 0), (![2, -115, -92, 1], 0),
          (![0, -130, -90, 1], 0), (![2, -110, -92, 1], 0), (![25, -105, -90, 1], 0),
          (![7, -115, -92, 1], 0), (![24, -36, -72, 4], 0), (![22, -90, -88, 2], 0),
          (![21, -131, -88, 1], 0), (![11, -93, -90, 1], 0), (![9, -114, -90, 3], 0),
          (![7, -120, -92, 1], 0), (![23, -123, -90, 1], 0), (![33, 99, 0, 33], 0),
          (![2, -54, -80, 2], 0), (![6, -126, -90, 2], 0), (![28, -117, -90, 1], 0),
          (![7, -105, -92, 1], 0), (![19, -122, -91, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block040_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 40
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block040Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 041 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block041Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![12, -120, -92, 1], 0), (![35, -35, -70, 7], 0), (![2, -125, -92, 1], 0),
          (![20, -120, -90, 2], 0), (![26, -90, -88, 2], 0), (![24, -125, -90, 1], 0),
          (![7, -125, -92, 1], 0), (![15, -127, -91, 1], 0), (![17, -110, -92, 1], 0),
          (![18, -111, -90, 3], 0), (![23, -127, -90, 1], 0), (![10, -82, -88, 2], 0),
          (![0, -36, -72, 12], 0), (![11, -133, -90, 1], 0), (![12, -125, -92, 1], 0),
          (![7, -117, -93, 1], 0), (![3, -121, -93, 1], 0), (![0, -135, -90, 1], 0),
          (![17, -105, -92, 1], 0), (![0, -16, -64, 16], 0), (![56, -14, -56, 14], 0),
          (![1, -87, -90, 1], 0), (![22, -115, -92, 1], 0), (![1, -124, -93, 1], 0),
          (![7, -123, -93, 1], 0), (![8, -139, -88, 1], 0), (![17, -125, -92, 1], 0),
          (![0, -126, -84, 6], 0), (![0, -124, -92, 2], 0), (![13, -79, -88, 1], 0),
          (![24, -111, -90, 3], 0), (![24, -130, -90, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block041_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 41
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block041Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 042 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block042Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 41], 0), (![1, -137, -90, 1], 0), (![22, -105, -92, 1], 0),
          (![8, -124, -92, 2], 0), (![0, -126, -92, 2], 0), (![0, -85, -90, 1], 0),
          (![1, -115, -94, 1], 0), (![0, -114, -94, 1], 0), (![1, -120, -94, 1], 0),
          (![4, -119, -94, 1], 0), (![0, -111, -94, 1], 0), (![0, 110, 0, 22], 0),
          (![8, -56, -80, 8], 0), (![3, -129, -90, 3], 0), (![0, -109, -94, 1], 0),
          (![10, -116, -94, 1], 0), (![36, -99, -81, 9], 0), (![5, -109, -94, 1], 0),
          (![1, -125, -94, 1], 0), (![12, -52, -80, 4], 0), (![8, -138, -88, 2], 0),
          (![13, -115, -94, 1], 0), (![2, -135, -92, 1], 0), (![0, -106, -94, 1], 0),
          (![4, -106, -94, 1], 0), (![38, -129, -88, 1], 0), (![1, -105, -94, 1], 0),
          (![14, -98, -92, 2], 0), (![10, -96, -92, 2], 0), (![11, -125, -94, 1], 0),
          (![17, -95, -92, 1], 0), (![0, -114, -93, 3], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block042_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 42
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block042Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 043 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block043Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![5, -104, -94, 1], 0), (![13, -125, -94, 1], 0), (![60, -69, -78, 3], 0),
          (![16, -134, -90, 2], 0), (![8, -94, -92, 2], 0), (![11, -105, -94, 1], 0),
          (![20, -85, -90, 1], 0), (![3, -122, -95, 1], 0), (![3, -123, -95, 1], 0),
          (![0, -131, -94, 1], 0), (![4, -131, -94, 1], 0), (![34, 102, 0, 34], 0),
          (![40, -60, -80, 4], 0), (![4, -101, -94, 1], 0), (![17, -135, -92, 1], 0),
          (![11, -130, -94, 1], 0), (![11, -122, -95, 1], 0), (![63, -63, -72, 9], 0),
          (![9, -101, -94, 1], 0), (![12, -116, -92, 4], 0), (![24, -126, -84, 6], 0),
          (![24, -85, -90, 1], 0), (![32, -125, -92, 1], 0), (![8, -127, -95, 1], 0),
          (![16, -118, -95, 1], 0), (![3, -143, -90, 1], 0), (![24, -111, -94, 1], 0),
          (![10, -134, -92, 2], 0), (![14, -92, -92, 2], 0), (![9, -99, -94, 1], 0),
          (![1, -135, -94, 1], 0), (![11, -128, -95, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block043_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 43
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block043Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 044 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block044Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![26, -120, -94, 1], 0), (![2, -121, -96, 1], 0), (![0, -123, -96, 1], 0),
          (![0, 0, 0, 42], 0), (![74, -74, -76, 2], 0), (![0, -113, -96, 1], 0),
          (![3, -81, -90, 3], 0), (![0, -112, -96, 1], 0), (![2, -126, -96, 1], 0),
          (![10, -117, -96, 1], 0), (![0, -127, -96, 1], 0), (![48, -118, -88, 2], 0),
          (![12, -124, -92, 4], 0), (![5, -127, -96, 1], 0), (![1, -95, -94, 1], 0),
          (![4, -128, -96, 1], 0), (![12, -124, -96, 1], 0), (![2, -129, -96, 1], 0),
          (![26, -105, -94, 1], 0), (![64, -108, -80, 4], 0), (![20, -134, -92, 2], 0),
          (![66, -117, -78, 3], 0), (![7, -21, -70, 7], 0), (![4, -94, -94, 1], 0),
          (![12, -129, -93, 3], 0), (![17, -121, -96, 1], 0), (![4, -139, -94, 1], 0),
          (![2, -118, -96, 2], 0), (![4, -116, -96, 2], 0), (![9, -107, -96, 1], 0),
          (![10, -107, -96, 1], 0), (![16, -133, -95, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block044_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 44
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block044Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 045 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block045Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![15, -128, -96, 1], 0), (![19, -123, -96, 1], 0), (![5, -133, -96, 1], 0),
          (![4, -124, -96, 2], 0), (![0, -150, -80, 2], 0), (![50, -115, -90, 1], 0),
          (![14, -107, -96, 1], 0), (![39, -96, -90, 3], 0), (![20, -112, -96, 1], 0),
          (![4, -103, -96, 1], 0), (![33, -129, -90, 3], 0), (![12, -122, -96, 2], 0),
          (![28, -28, -72, 4], 0), (![2, -151, -86, 1], 0), (![9, -103, -96, 1], 0),
          (![5, -102, -96, 1], 0), (![19, -108, -96, 1], 0), (![14, -133, -96, 1], 0),
          (![2, -101, -96, 1], 0), (![40, -120, -80, 8], 0), (![16, -122, -96, 2], 0),
          (![0, -137, -96, 1], 0), (![4, -137, -96, 1], 0), (![24, -112, -96, 1], 0),
          (![25, -136, -94, 1], 0), (![9, -141, -90, 3], 0), (![1, -121, -98, 1], 0),
          (![20, -86, -92, 2], 0), (![24, -120, -90, 6], 0), (![27, -121, -96, 1], 0),
          (![6, -119, -98, 1], 0), (![1, -116, -98, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block045_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 45
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block045Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 046 of representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block046Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![7, -118, -98, 1], 0), (![8, -119, -98, 1], 0), (![7, -99, -96, 1], 0),
          (![16, -128, -96, 2], 0), (![6, -102, -96, 2], 0), (![3, -129, -98, 1], 0),
          (![19, -141, -94, 1], 0), (![0, 0, 0, 43], 0), (![2, -112, -98, 1], 0),
          (![0, 115, 0, 23], 0), (![3, -131, -98, 1], 0), (![18, -138, -60, 6], 0),
          (![32, -104, -88, 8], 0), (![6, -131, -98, 1], 0), (![6, -105, -96, 3], 0),
          (![26, -52, -78, 13], 0), (![8, -143, -95, 1], 0), (![2, -133, -98, 1], 0),
          (![1, -109, -98, 1], 0), (![0, -116, -96, 4], 0), (![26, -118, -96, 2], 0),
          (![7, -133, -98, 1], 0), (![18, -119, -98, 1], 0), (![2, -108, -98, 1], 0),
          (![0, -124, -99, 1], 0), (![13, -145, -94, 1], 0), (![22, -101, -96, 1], 0),
          (![6, -98, -96, 2], 0), (![8, -122, -98, 2], 0), (![48, -99, -90, 3], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block046_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code 46
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block046Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Witnesses :
    Fin 47 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block005Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block006Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block007Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block008Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block009Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block010Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block011Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block012Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block013Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block014Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block015Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block016Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block017Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block018Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block019Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block020Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block021Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block022Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block023Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block024Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block025Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block026Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block027Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block028Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block029Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block030Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block031Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block032Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block033Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block034Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block035Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block036Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block037Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block038Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block039Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block040Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block041Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block042Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block043Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block044Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block045Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block046Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative096_checked :
    ∀ b : Fin 47,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block005_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block006_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block007_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block008_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block009_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block010_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block011_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block012_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block013_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block014_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block015_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block016_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block017_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block018_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block019_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block020_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block021_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block022_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block023_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block024_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block025_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block026_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block027_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block028_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block029_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block030_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block031_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block032_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block033_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block034_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block035_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block036_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block037_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block038_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block039_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block040_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block041_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block042_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block043_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block044_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block045_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Block046_checked

/-- The checked finite certificate for representative 096. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative096 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative096_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative096Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative096_checked

/-- Escalation code for representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 3, 18)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative097_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 1], 0), (![1, -1, -1, 1], 0), (![0, -4, -3, 1], 0), (![0, 0, 0, 2], 0),
          (![2, -2, -2, 2], 0), (![0, -5, -5, 1], 0), (![1, -8, -5, 1], 0),
          (![0, 0, 0, 3], 0), (![3, -4, -6, 1], 0), (![0, -8, -7, 1], 0),
          (![3, -3, -3, 3], 0), (![0, -8, -6, 2], 0), (![0, 0, 0, 4], 0),
          (![4, -9, -8, 1], 0), (![2, -10, -9, 1], 0), (![0, -4, -8, 1], 0),
          (![4, -4, -8, 1], 0), (![6, -5, -8, 1], 0), (![3, -13, -10, 1], 0),
          (![4, -4, -4, 4], 0), (![0, -10, -10, 2], 0), (![1, -14, -11, 1], 0),
          (![1, -16, -11, 1], 0), (![8, -12, -10, 1], 0), (![0, -12, -12, 1], 0),
          (![0, -12, -9, 3], 0), (![5, -13, -12, 1], 0), (![2, -16, -10, 2], 0),
          (![0, 0, 0, 6], 0), (![3, -15, -13, 1], 0), (![0, -19, -13, 1], 0),
          (![4, -8, -12, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -20, -8, 1], 0), (![2, -15, -14, 1], 0), (![10, -17, -12, 1], 0),
          (![6, -8, -12, 2], 0), (![0, -16, -14, 2], 0), (![1, -18, -15, 1], 0),
          (![11, -15, -13, 1], 0), (![0, 0, 0, 7], 0), (![16, -8, -10, 1], 0),
          (![3, -22, -15, 1], 0), (![1, -21, -16, 1], 0), (![6, -6, -6, 6], 0),
          (![0, -16, -12, 4], 0), (![2, -23, -16, 1], 0), (![0, -15, -15, 3], 0),
          (![3, -24, -16, 1], 0), (![6, -14, -16, 1], 0), (![4, -22, -17, 1], 0),
          (![5, -23, -17, 1], 0), (![0, 0, 0, 8], 0), (![8, -18, -16, 2], 0),
          (![0, -19, -18, 1], 0), (![1, -25, -18, 1], 0), (![4, -24, -18, 1], 0),
          (![0, -16, -18, 1], 0), (![0, -28, -17, 1], 0), (![7, -7, -7, 7], 0),
          (![4, -20, -18, 2], 0), (![0, -8, -16, 2], 0), (![3, -24, -15, 3], 0),
          (![8, -9, -16, 1], 0), (![5, -14, -18, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 9], 0), (![3, -23, -20, 1], 0), (![3, -27, -20, 1], 0),
          (![8, -8, -16, 2], 0), (![12, -10, -16, 2], 0), (![6, -27, -20, 1], 0),
          (![1, -26, -21, 1], 0), (![6, -6, -16, 1], 0), (![5, -30, -20, 1], 0),
          (![1, -29, -21, 1], 0), (![6, -17, -20, 1], 0), (![6, -26, -20, 2], 0),
          (![8, -8, -8, 8], 0), (![0, -27, -22, 1], 0), (![0, -23, -22, 1], 0),
          (![9, -12, -18, 3], 0), (![8, -32, -20, 1], 0), (![2, -31, -22, 1], 0),
          (![0, -24, -21, 3], 0), (![0, -20, -20, 4], 0), (![2, -28, -22, 2], 0),
          (![1, -30, -23, 1], 0), (![5, -29, -23, 1], 0), (![2, -34, -22, 1], 0),
          (![10, -22, -22, 1], 0), (![8, -34, -21, 1], 0), (![0, -34, -23, 1], 0),
          (![2, -32, -22, 2], 0), (![16, -24, -20, 2], 0), (![1, -35, -23, 1], 0),
          (![10, -31, -23, 1], 0), (![9, -18, -22, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 003 of representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block003Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, 0, 11], 0), (![9, -9, -9, 9], 0), (![0, -30, -25, 1], 0),
          (![0, -24, -24, 2], 0), (![0, -24, -18, 6], 0), (![3, -33, -25, 1], 0),
          (![0, -35, -25, 1], 0), (![10, -10, -20, 1], 0), (![12, -36, -22, 1], 0),
          (![5, -35, -25, 1], 0), (![1, -31, -26, 1], 0), (![10, -26, -24, 2], 0),
          (![4, -32, -20, 4], 0), (![1, -38, -25, 1], 0), (![6, -29, -26, 1], 0),
          (![1, -26, -26, 1], 0), (![7, -28, -26, 1], 0), (![8, -29, -26, 1], 0),
          (![0, -33, -27, 1], 0), (![0, 0, 0, 12], 0), (![6, -30, -26, 2], 0),
          (![2, -36, -27, 1], 0), (![12, -27, -24, 3], 0), (![12, -32, -26, 1], 0),
          (![2, -22, -26, 1], 0), (![4, -38, -27, 1], 0), (![3, -41, -26, 1], 0),
          (![0, -38, -26, 2], 0), (![8, -16, -24, 2], 0), (![9, -37, -27, 1], 0),
          (![0, -29, -28, 1], 0), (![22, -34, -22, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block003_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code 3
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block003Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 004 of representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block004Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![6, -30, -28, 1], 0), (![4, -39, -28, 1], 0), (![4, -42, -27, 1], 0),
          (![6, -40, -16, 2], 0), (![4, -30, -28, 2], 0), (![6, -30, -27, 3], 0),
          (![9, -39, -28, 1], 0), (![0, 0, 0, 13], 0), (![0, -12, -24, 3], 0),
          (![0, -28, -21, 7], 0), (![6, -25, -28, 1], 0), (![20, -34, -24, 2], 0),
          (![12, -16, -24, 4], 0), (![0, -35, -30, 1], 0), (![1, -33, -30, 1], 0),
          (![0, -40, -30, 1], 0), (![3, -32, -30, 1], 0), (![11, -11, -11, 11], 0),
          (![8, -37, -30, 1], 0), (![0, -32, -28, 4], 0), (![2, -36, -30, 2], 0),
          (![3, -43, -30, 1], 0), (![1, -39, -31, 1], 0), (![12, -12, -24, 3], 0),
          (![3, -28, -30, 1], 0), (![3, -41, -31, 1], 0), (![18, -15, -24, 3], 0),
          (![22, -30, -26, 2], 0), (![0, 0, 0, 14], 0), (![1, -44, -31, 1], 0),
          (![11, -43, -30, 1], 0), (![8, -20, -28, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block004_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code 4
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block004Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 005 of representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block005Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![13, -42, -30, 1], 0), (![2, -41, -32, 1], 0), (![0, -43, -32, 1], 0),
          (![32, -16, -20, 2], 0), (![6, -44, -30, 2], 0), (![0, -33, -32, 1], 0),
          (![4, -33, -32, 1], 0), (![0, -32, -32, 1], 0), (![2, -46, -32, 1], 0),
          (![9, -39, -30, 3], 0), (![3, -40, -33, 1], 0), (![2, -42, -32, 2], 0),
          (![12, -12, -12, 12], 0), (![6, -40, -33, 1], 0), (![3, -45, -33, 1], 0),
          (![4, -48, -32, 1], 0), (![12, -44, -32, 1], 0), (![4, -46, -33, 1], 0),
          (![10, -41, -33, 1], 0), (![0, -32, -24, 8], 0), (![4, -46, -32, 2], 0),
          (![10, -44, -33, 1], 0), (![2, -45, -34, 1], 0), (![0, -20, -30, 1], 0),
          (![7, -40, -34, 1], 0), (![5, -49, -33, 1], 0), (![2, -35, -34, 1], 0),
          (![0, -30, -30, 6], 0), (![6, -48, -32, 2], 0), (![0, -51, -33, 1], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block005_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code 5
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block005Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Witnesses :
    Fin 6 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block002Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block003Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block004Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block005Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative097_checked :
    ∀ b : Fin 6,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block002_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block003_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block004_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Block005_checked

/-- The checked finite certificate for representative 097. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative097 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative097_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative097Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative097_checked

/-- Escalation code for representative 098. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Code :
    OneTwoFiveNeighborTwentyNineUpgradeCode :=
  (7, 3, 19)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative098_tail_checked :
    oneTwoFiveNeighborTwentyNineUpgradeTailCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Code =
      true :=
  by decide +kernel

/-- Finite witness data for block 000 of representative 098. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block000Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, -1, 1], 0), (![1, 3, 0, 1], 0), (![3, -3, -2, 1], 0), (![0, 0, -2, 2], 0),
          (![2, 6, 0, 2], 0), (![1, -7, -4, 1], 0), (![0, -5, -6, 1], 0),
          (![0, 0, -3, 3], 0), (![1, -8, -7, 1], 0), (![3, -3, -6, 1], 0),
          (![3, 9, 0, 3], 0), (![6, -6, -4, 2], 0), (![0, 0, -4, 4], 0),
          (![0, -5, -8, 1], 0), (![3, -13, -8, 1], 0), (![1, -13, -9, 1], 0),
          (![0, -10, -10, 1], 0), (![1, -13, -10, 1], 0), (![0, -15, -10, 1], 0),
          (![4, 12, 0, 4], 0), (![2, -14, -8, 2], 0), (![5, -15, -10, 1], 0),
          (![0, -5, -10, 1], 0), (![1, -17, -11, 1], 0), (![3, -12, -12, 1], 0),
          (![9, -9, -6, 3], 0), (![6, -13, -12, 1], 0), (![0, -10, -12, 2], 0),
          (![0, 0, -6, 6], 0), (![8, -13, -12, 1], 0), (![1, -7, -12, 1], 0),
          (![0, -20, -13, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block000_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Code 0
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block000Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 001 of representative 098. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block001Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![3, -18, -14, 1], 0), (![1, -13, -14, 1], 0), (![6, -17, -14, 1], 0),
          (![2, -16, -14, 2], 0), (![6, -6, -12, 2], 0), (![8, -17, -14, 1], 0),
          (![1, -23, -14, 1], 0), (![0, 0, -7, 7], 0), (![0, -20, -16, 1], 0),
          (![1, -17, -16, 1], 0), (![0, -15, -16, 1], 0), (![6, 18, 0, 6], 0),
          (![12, -12, -8, 4], 0), (![5, -15, -16, 1], 0), (![3, -21, -12, 3], 0),
          (![1, -23, -17, 1], 0), (![3, -12, -16, 1], 0), (![5, -25, -16, 1], 0),
          (![3, -27, -14, 1], 0), (![0, 0, -8, 8], 0), (![0, -10, -16, 2], 0),
          (![0, -25, -18, 1], 0), (![3, -17, -18, 1], 0), (![3, -28, -16, 1], 0),
          (![1, -23, -19, 1], 0), (![0, -15, -18, 1], 0), (![7, 21, 0, 7], 0),
          (![6, -26, -16, 2], 0), (![2, -26, -18, 2], 0), (![0, -15, -18, 3], 0),
          (![0, -25, -20, 1], 0), (![1, -22, -20, 1], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block001_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Code 1
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block001Witnesses =
      true :=
  by decide +kernel

/-- Finite witness data for block 002 of representative 098. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block002Witnesses :
    Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun r ↦
  (#[(![0, 0, -9, 9], 0), (![3, -27, -20, 1], 0), (![11, -27, -18, 1], 0),
          (![0, -20, -20, 2], 0), (![2, -26, -20, 2], 0), (![3, 3, -12, 1], 0),
          (![3, -17, -20, 1], 0), (![3, -28, -21, 1], 0), (![0, -30, -21, 1], 0),
          (![6, -17, -20, 1], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0), (![0, 0, 0, 0], 0),
          (![0, 0, 0, 0], 0)] :
        Array OneTwoFiveNeighborTwentyNineUpgradeWitness).getD
    r.val (![0, 0, 0, 0], 0)

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block002_checked :
    oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Code 2
        oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block002Witnesses =
      true :=
  by decide +kernel

/-- Finite witness vectors for representative 098. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Witnesses :
    Fin 3 → Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness := fun b ↦
  (#[oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block000Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block001Witnesses,
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block002Witnesses] :
        Array (Fin 32 → OneTwoFiveNeighborTwentyNineUpgradeWitness)).getD
    b.val (fun _ ↦ (![0, 0, 0, 0], 0))

theorem oneTwoFiveNeighborTwentyNineUpgradeRepresentative098_checked :
    ∀ b : Fin 3,
      oneTwoFiveNeighborTwentyNineUpgradeBlockCheck
          oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Code b.val
          (oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Witnesses b) =
        true :=
  by
  intro b
  fin_cases b
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block000_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block001_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Block002_checked

/-- The checked finite certificate for representative 098. -/
def oneTwoFiveNeighborTwentyNineUpgradeRepresentative098 :
    OneTwoFiveNeighborTwentyNineUpgradeCertificate
    where
  code := oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Code
  valid := by decide +kernel
  tail_checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative098_tail_checked
  witnesses := oneTwoFiveNeighborTwentyNineUpgradeRepresentative098Witnesses
  checked := oneTwoFiveNeighborTwentyNineUpgradeRepresentative098_checked

end Freely290
