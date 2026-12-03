/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoTwoEscalation.Batch01

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.RegularTernaryTail

/-! # Universal positive truant-seven extensions of the 122 seed

Most representatives contain a diagonal 122 tail whose fourth coefficient
is not divisible by eight. The remaining representatives use an integral
coset of three squares. Both arguments give infinite tails, and the finite
initial witnesses below are checked separately in the kernel.
-/


@[expose] public section

namespace Freely290

/-- Finite witness vectors for representative 030. -/
def oneTwoTwoUpgradeRepresentative030Witnesses : Fin 54 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, -2, 1], ![1, 2, -2, 1], ![0, 3, -2, 1], ![0, 4, 0, 1],
    ![1, 1, 4, 1], ![1, 3, -4, 1], ![0, 5, -2, 1], ![4, 2, 4, 1], ![0, 6, 0, 1],
    ![0, 1, 6, 1], ![1, 2, 6, 1], ![0, 3, 6, 1], ![0, 7, -2, 1], ![1, 4, 6, 1],
    ![0, 0, -8, 1], ![0, 2, -8, 1], ![0, 0, 8, 1], ![0, 2, 8, 1], ![0, 4, -8, 1],
    ![2, 3, 8, 1], ![0, 4, 8, 1], ![0, 7, 6, 1], ![3, -9, 2, 1], ![0, 1, -10, 1],
    ![0, 10, 0, 1], ![0, 3, -10, 1], ![2, 0, 10, 1], ![1, 4, -10, 1], ![4, 1, 10, 1],
    ![0, 5, -10, 1], ![0, 8, -8, 1], ![4, 10, 4, 1], ![0, 8, 8, 1], ![1, -11, -4, 1],
    ![1, 1, -12, 1], ![0, 7, -10, 1], ![1, 3, -12, 1], ![1, 1, 12, 1], ![3, 0, 12, 1],
    ![0, 10, -8, 1], ![1, 5, -12, 1], ![0, 10, 8, 1], ![0, -13, -2, 1], ![0, -9, -10, 1],
    ![2, 12, -6, 1], ![1, 12, 6, 1], ![1, 7, -12, 1], ![2, 0, -14, 1], ![0, 14, 0, 1],
    ![1, 7, 12, 1], ![0, 1, 14, 1], ![0, -13, 6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative030_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative030Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative030_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative030Code
        oneTwoTwoUpgradeRepresentative030Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 030. -/
def oneTwoTwoUpgradeRepresentative030 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative030Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative030_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative030Witnesses
  checked := oneTwoTwoUpgradeRepresentative030_checked

/-- Escalation code for representative 031. -/
def oneTwoTwoUpgradeRepresentative031Code : OneTwoTwoUpgradeCode :=
  (6, 7, 9)

/-- Finite witness vectors for representative 031. -/
def oneTwoTwoUpgradeRepresentative031Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![1, 1, 2, 1], ![0, 0, -4, 1], ![0, 2, -4, 1],
    ![0, 0, 4, 1], ![0, 2, 4, 1], ![0, 4, -4, 1], ![1, 1, -6, 1], ![0, 4, 4, 1],
    ![1, 3, -6, 1], ![1, 1, 6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative031_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative031Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative031_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative031Code
        oneTwoTwoUpgradeRepresentative031Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 031. -/
def oneTwoTwoUpgradeRepresentative031 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative031Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative031_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative031Witnesses
  checked := oneTwoTwoUpgradeRepresentative031_checked

/-- Escalation code for representative 032. -/
def oneTwoTwoUpgradeRepresentative032Code : OneTwoTwoUpgradeCode :=
  (6, 7, 10)

/-- Finite witness vectors for representative 032. -/
def oneTwoTwoUpgradeRepresentative032Witnesses : Fin 46 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![0, 1, 2, 1], ![1, 1, -4, 1], ![0, 3, 2, 1],
    ![1, 3, -4, 1], ![1, 1, 4, 1], ![0, 1, -6, 1], ![0, 5, 2, 1], ![0, 3, -6, 1],
    ![2, 6, -2, 1], ![1, 4, -6, 1], ![1, 5, 4, 1], ![0, 0, -8, 1], ![0, 2, -8, 1],
    ![1, 7, -4, 1], ![0, 8, 0, 1], ![0, 4, -8, 1], ![1, 7, 4, 1], ![0, 0, 8, 1],
    ![0, 2, 8, 1], ![2, 6, 6, 1], ![0, 6, -8, 1], ![0, 4, 8, 1], ![4, 1, -10, 1],
    ![0, 10, 0, 1], ![1, -9, 4, 1], ![0, -9, -6, 1], ![0, 6, 8, 1], ![0, 1, 10, 1],
    ![1, 2, 10, 1], ![0, 3, 10, 1], ![0, -11, 2, 1], ![1, 4, 10, 1], ![1, 3, -12, 1],
    ![0, 5, 10, 1], ![0, 12, 0, 1], ![0, -11, -6, 1], ![0, 10, -8, 1], ![6, 3, -12, 1],
    ![2, -9, 8, 1], ![0, 7, 10, 1], ![3, 0, 12, 1], ![1, 3, 12, 1], ![0, 1, -14, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative032_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative032Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative032_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative032Code
        oneTwoTwoUpgradeRepresentative032Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 032. -/
def oneTwoTwoUpgradeRepresentative032 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative032Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative032_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative032Witnesses
  checked := oneTwoTwoUpgradeRepresentative032_checked

/-- Escalation code for representative 033. -/
def oneTwoTwoUpgradeRepresentative033Code : OneTwoTwoUpgradeCode :=
  (6, 7, 11)

/-- Finite witness vectors for representative 033. -/
def oneTwoTwoUpgradeRepresentative033Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 1, 1], ![0, 0, 2, 1], ![0, 2, 2, 1], ![0, 1, 3, 1],
    ![1, 2, 3, 1], ![0, 0, 4, 1], ![0, 2, 4, 1], ![1, 4, 3, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative033_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative033Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative033_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative033Code
        oneTwoTwoUpgradeRepresentative033Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 033. -/
def oneTwoTwoUpgradeRepresentative033 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative033Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative033_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative033Witnesses
  checked := oneTwoTwoUpgradeRepresentative033_checked

/-- Escalation code for representative 034. -/
def oneTwoTwoUpgradeRepresentative034Code : OneTwoTwoUpgradeCode :=
  (6, 7, 12)

/-- Finite witness vectors for representative 034. -/
def oneTwoTwoUpgradeRepresentative034Witnesses : Fin 30 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![0, 3, -2, 1], ![2, 0, 2, 1], ![0, 4, 0, 1],
    ![4, 1, 2, 1], ![0, 5, -2, 1], ![1, 1, 4, 1], ![1, 5, -4, 1], ![0, 6, 0, 1],
    ![2, 4, -6, 1], ![0, 0, -8, 1], ![0, 2, -8, 1], ![0, 1, 6, 1], ![1, 2, 6, 1],
    ![0, 3, 6, 1], ![0, 8, 0, 1], ![1, 4, 6, 1], ![2, 5, -8, 1], ![0, 1, -10, 1],
    ![0, 6, -8, 1], ![0, 0, 8, 1], ![0, 2, 8, 1], ![1, 4, -10, 1], ![2, 3, 8, 1],
    ![0, 4, 8, 1], ![7, 1, -10, 1], ![0, 8, -8, 1], ![1, 6, -10, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative034_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative034Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative034_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative034Code
        oneTwoTwoUpgradeRepresentative034Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 034. -/
def oneTwoTwoUpgradeRepresentative034 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative034Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative034_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative034Witnesses
  checked := oneTwoTwoUpgradeRepresentative034_checked

/-- Escalation code for representative 035. -/
def oneTwoTwoUpgradeRepresentative035Code : OneTwoTwoUpgradeCode :=
  (6, 7, 13)

/-- Finite witness vectors for representative 035. -/
def oneTwoTwoUpgradeRepresentative035Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![0, 2, 1, 1], ![1, 1, -5, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative035_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative035Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative035_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative035Code
        oneTwoTwoUpgradeRepresentative035Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 035. -/
def oneTwoTwoUpgradeRepresentative035 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative035Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative035_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative035Witnesses
  checked := oneTwoTwoUpgradeRepresentative035_checked

/-- Escalation code for representative 036. -/
def oneTwoTwoUpgradeRepresentative036Code : OneTwoTwoUpgradeCode :=
  (6, 7, 14)

/-- Finite witness vectors for representative 036. -/
def oneTwoTwoUpgradeRepresentative036Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![3, 0, -4, 1], ![0, 1, 2, 1], ![0, 1, -6, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative036_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative036Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative036_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative036Code
        oneTwoTwoUpgradeRepresentative036Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 036. -/
def oneTwoTwoUpgradeRepresentative036 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative036Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative036_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative036Witnesses
  checked := oneTwoTwoUpgradeRepresentative036_checked

/-- Escalation code for representative 037. -/
def oneTwoTwoUpgradeRepresentative037Code : OneTwoTwoUpgradeCode :=
  (6, 8, 8)

/-- Finite witness vectors for representative 037. -/
def oneTwoTwoUpgradeRepresentative037Witnesses : Fin 53 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 0, -2, 1], ![0, -1, -3, 1], ![0, 1, 3, 1], ![1, -3, -3, 1],
    ![1, 2, -4, 1], ![0, 1, -5, 1], ![0, -1, 5, 1], ![0, -4, 4, 1], ![0, -2, -6, 1],
    ![1, 0, 6, 1], ![0, 2, 6, 1], ![1, 1, -7, 1], ![1, 4, -6, 1], ![0, 3, -7, 1],
    ![0, 0, -8, 1], ![1, -2, -8, 1], ![0, 0, 8, 1], ![0, -6, 6, 1], ![1, -5, 7, 1],
    ![0, 5, 7, 1], ![0, -3, -9, 1], ![1, 1, 9, 1], ![1, -7, -7, 1], ![0, 3, 9, 1],
    ![0, 2, -10, 1], ![0, 5, -9, 1], ![0, -2, 10, 1], ![2, -4, -10, 1], ![0, -1, -11, 1],
    ![0, -8, -8, 1], ![1, -3, -11, 1], ![0, 1, 11, 1], ![1, -7, 9, 1], ![0, 8, 8, 1],
    ![2, 3, 11, 1], ![0, 6, 10, 1], ![4, 0, -12, 1], ![0, -4, -12, 1], ![0, 4, -12, 1],
    ![3, 5, 11, 1], ![0, 1, -13, 1], ![0, 4, 12, 1], ![0, -7, 11, 1], ![0, -1, 13, 1],
    ![1, 7, 11, 1], ![1, -3, 13, 1], ![2, -5, -13, 1], ![0, -2, -14, 1], ![3, 5, -13, 1],
    ![0, -10, 10, 1], ![1, 0, 14, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative037_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative037Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative037_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative037Code
        oneTwoTwoUpgradeRepresentative037Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 037. -/
def oneTwoTwoUpgradeRepresentative037 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative037Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative037_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative037Witnesses
  checked := oneTwoTwoUpgradeRepresentative037_checked

/-- Escalation code for representative 038. -/
def oneTwoTwoUpgradeRepresentative038Code : OneTwoTwoUpgradeCode :=
  (6, 8, 9)

/-- Finite witness vectors for representative 038. -/
def oneTwoTwoUpgradeRepresentative038Witnesses : Fin 50 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -2, 0, 1], ![1, 2, -2, 1], ![0, 0, -4, 1], ![0, -4, -2, 1],
    ![0, 0, 4, 1], ![0, 4, 2, 1], ![2, 2, 4, 1], ![3, -4, -4, 1], ![1, 2, -6, 1],
    ![1, -6, 2, 1], ![0, -4, -6, 1], ![0, 4, -6, 1], ![1, 6, -4, 1], ![0, 0, -8, 1],
    ![0, 4, 6, 1], ![1, -6, -6, 1], ![0, 8, 0, 1], ![0, 0, 8, 1], ![1, -2, 8, 1],
    ![0, -8, 4, 1], ![2, 6, 6, 1], ![0, 8, 4, 1], ![2, -6, -8, 1], ![1, 2, -10, 1],
    ![2, -10, -2, 1], ![0, -4, -10, 1], ![0, 4, -10, 1], ![1, 6, 8, 1], ![0, -8, -8, 1],
    ![2, 10, -4, 1], ![0, -4, 10, 1], ![0, 4, 10, 1], ![0, 0, -12, 1], ![1, -2, -12, 1],
    ![0, 8, 8, 1], ![0, -12, 2, 1], ![1, 10, 6, 1], ![0, 12, -2, 1], ![0, 0, 12, 1],
    ![1, -2, 12, 1], ![2, 2, 12, 1], ![0, -12, -6, 1], ![1, 6, -12, 1], ![3, -4, 12, 1],
    ![0, -12, 6, 1], ![3, 8, 10, 1], ![1, 2, -14, 1], ![0, -8, -12, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative038_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative038Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative038_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative038Code
        oneTwoTwoUpgradeRepresentative038Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 038. -/
def oneTwoTwoUpgradeRepresentative038 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative038Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative038_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative038Witnesses
  checked := oneTwoTwoUpgradeRepresentative038_checked

/-- Escalation code for representative 039. -/
def oneTwoTwoUpgradeRepresentative039Code : OneTwoTwoUpgradeCode :=
  (6, 8, 10)

/-- Finite witness vectors for representative 039. -/
def oneTwoTwoUpgradeRepresentative039Witnesses : Fin 45 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 1, 1], ![1, 0, 2, 1], ![0, 2, 2, 1], ![1, 1, 3, 1],
    ![1, 1, -5, 1], ![0, 3, 3, 1], ![0, 3, -5, 1], ![0, 2, -6, 1], ![0, -4, 4, 1],
    ![0, 1, -7, 1], ![1, 3, 5, 1], ![0, -2, 6, 1], ![0, 0, -8, 1], ![1, -2, -8, 1],
    ![0, -1, 7, 1], ![1, 4, 6, 1], ![0, -1, -9, 1], ![2, 1, -9, 1], ![0, 0, 8, 1],
    ![1, -2, 8, 1], ![0, 6, 6, 1], ![0, -2, -10, 1], ![1, 6, -8, 1], ![0, 1, 9, 1],
    ![1, -4, -10, 1], ![1, 4, -10, 1], ![2, -1, -11, 1], ![0, -3, -11, 1], ![1, 0, 10, 1],
    ![0, 2, 10, 1], ![0, 6, -10, 1], ![1, -5, -11, 1], ![0, 5, -11, 1], ![0, -8, 8, 1],
    ![0, -4, -12, 1], ![0, 4, -12, 1], ![0, 3, 11, 1], ![1, 1, -13, 1], ![2, 8, -10, 1],
    ![0, 3, -13, 1], ![4, 6, 10, 1], ![1, 2, 12, 1], ![0, -5, -13, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative039_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative039Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative039_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative039Code
        oneTwoTwoUpgradeRepresentative039Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 039. -/
def oneTwoTwoUpgradeRepresentative039 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative039Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative039_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative039Witnesses
  checked := oneTwoTwoUpgradeRepresentative039_checked

/-- Escalation code for representative 040. -/
def oneTwoTwoUpgradeRepresentative040Code : OneTwoTwoUpgradeCode :=
  (6, 8, 11)

/-- Finite witness vectors for representative 040. -/
def oneTwoTwoUpgradeRepresentative040Witnesses : Fin 38 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, -1, 1], ![0, 0, 2, 1], ![1, -2, 2, 1], ![1, 0, 3, 1],
    ![0, 2, 3, 1], ![0, 0, 4, 1], ![1, -2, 4, 1], ![0, -6, -1, 1], ![0, -6, 1, 1],
    ![0, 2, 5, 1], ![2, -6, 2, 1], ![0, 0, 6, 1], ![1, -2, 6, 1], ![2, 2, 6, 1],
    ![0, -8, 0, 1], ![1, 0, 7, 1], ![0, 2, 7, 1], ![1, 8, 1, 1], ![0, 8, 2, 1],
    ![0, 0, -10, 1], ![0, -8, 4, 1], ![1, 6, 6, 1], ![0, 8, 4, 1], ![0, -6, 7, 1],
    ![1, 0, 9, 1], ![0, 2, 9, 1], ![0, -8, 6, 1], ![4, -2, 9, 1], ![0, 8, 6, 1],
    ![0, 0, -12, 1], ![1, -2, -12, 1], ![2, 2, -12, 1], ![0, -6, 9, 1], ![3, -10, 5, 1],
    ![0, -8, -10, 1], ![1, 0, 11, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative040_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative040Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative040_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative040Code
        oneTwoTwoUpgradeRepresentative040Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 040. -/
def oneTwoTwoUpgradeRepresentative040 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative040Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative040_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative040Witnesses
  checked := oneTwoTwoUpgradeRepresentative040_checked

/-- Escalation code for representative 041. -/
def oneTwoTwoUpgradeRepresentative041Code : OneTwoTwoUpgradeCode :=
  (6, 8, 12)

/-- Finite witness vectors for representative 041. -/
def oneTwoTwoUpgradeRepresentative041Witnesses : Fin 29 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, 1, 1], ![2, 1, 1, 1], ![0, -2, 2, 1], ![2, -1, -5, 1],
    ![0, -3, -5, 1], ![0, -2, -6, 1], ![1, 3, 3, 1], ![0, -1, -7, 1], ![1, -4, -6, 1],
    ![0, -4, 4, 1], ![0, 0, -8, 1], ![0, 3, 5, 1], ![1, 0, 6, 1], ![0, 2, 6, 1],
    ![0, 1, -9, 1], ![3, -4, -8, 1], ![0, 1, 7, 1], ![2, 3, -9, 1], ![1, 0, -10, 1],
    ![0, 2, -10, 1], ![0, 0, 8, 1], ![1, -2, 8, 1], ![2, 2, 8, 1], ![1, 1, -11, 1],
    ![3, -1, -11, 1], ![0, -1, 9, 1], ![0, -6, -10, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative041_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative041Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative041_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative041Code
        oneTwoTwoUpgradeRepresentative041Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 041. -/
def oneTwoTwoUpgradeRepresentative041 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative041Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative041_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative041Witnesses
  checked := oneTwoTwoUpgradeRepresentative041_checked

/-- Escalation code for representative 042. -/
def oneTwoTwoUpgradeRepresentative042Code : OneTwoTwoUpgradeCode :=
  (6, 8, 13)

/-- Finite witness vectors for representative 042. -/
def oneTwoTwoUpgradeRepresentative042Witnesses : Fin 18 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![1, -2, 1, 1], ![0, -4, -1, 1], ![0, 4, -1, 1],
    ![3, -4, -3, 1], ![0, -4, -5, 1], ![0, 0, -7, 1], ![0, -4, 3, 1], ![0, 4, 3, 1],
    ![0, 0, 5, 1], ![1, -2, 5, 1], ![2, 2, 5, 1], ![1, -6, 3, 1], ![4, 4, -7, 1],
    ![0, -8, -3, 1], ![0, -8, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative042_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative042Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative042_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative042Code
        oneTwoTwoUpgradeRepresentative042Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 042. -/
def oneTwoTwoUpgradeRepresentative042 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative042Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative042_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative042Witnesses
  checked := oneTwoTwoUpgradeRepresentative042_checked

/-- Escalation code for representative 043. -/
def oneTwoTwoUpgradeRepresentative043Code : OneTwoTwoUpgradeCode :=
  (6, 8, 14)

/-- Finite witness vectors for representative 043. -/
def oneTwoTwoUpgradeRepresentative043Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -2, 0, 1], ![0, -1, -5, 1], ![0, -3, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative043_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative043Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative043_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative043Code
        oneTwoTwoUpgradeRepresentative043Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 043. -/
def oneTwoTwoUpgradeRepresentative043 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative043Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative043_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative043Witnesses
  checked := oneTwoTwoUpgradeRepresentative043_checked

/-- Escalation code for representative 044. -/
def oneTwoTwoUpgradeRepresentative044Code : OneTwoTwoUpgradeCode :=
  (6, 9, 9)

/-- Finite witness vectors for representative 044. -/
def oneTwoTwoUpgradeRepresentative044Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -2, 1], ![0, -2, 2, 1], ![0, 0, -4, 1], ![4, 0, 2, 1],
    ![0, 0, 4, 1], ![0, -4, -4, 1], ![3, -2, 4, 1], ![0, -2, -6, 1], ![0, 2, -6, 1],
    ![0, 4, 4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative044_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative044Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative044_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative044Code
        oneTwoTwoUpgradeRepresentative044Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 044. -/
def oneTwoTwoUpgradeRepresentative044 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative044Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative044_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative044Witnesses
  checked := oneTwoTwoUpgradeRepresentative044_checked

/-- Escalation code for representative 045. -/
def oneTwoTwoUpgradeRepresentative045Code : OneTwoTwoUpgradeCode :=
  (6, 9, 10)

/-- Finite witness vectors for representative 045. -/
def oneTwoTwoUpgradeRepresentative045Witnesses : Fin 42 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -2, -2, 1], ![1, 0, 2, 1], ![0, -2, -4, 1], ![0, 2, -4, 1],
    ![0, 4, 0, 1], ![0, -2, 4, 1], ![0, 2, 4, 1], ![1, -6, -2, 1], ![2, 2, -6, 1],
    ![0, -6, -4, 1], ![1, 6, -2, 1], ![1, -2, 6, 1], ![0, 0, -8, 1], ![0, -8, 0, 1],
    ![2, -4, 6, 1], ![0, -4, -8, 1], ![2, 4, 6, 1], ![0, 4, -8, 1], ![0, 0, 8, 1],
    ![1, 8, 2, 1], ![1, -8, -6, 1], ![0, -4, 8, 1], ![1, 2, -10, 1], ![0, 4, 8, 1],
    ![0, -10, -4, 1], ![2, -8, 6, 1], ![0, -8, -8, 1], ![0, -10, 4, 1], ![1, 0, 10, 1],
    ![0, 10, -4, 1], ![0, 8, -8, 1], ![0, -2, -12, 1], ![0, 2, -12, 1], ![1, 4, 10, 1],
    ![1, -12, 2, 1], ![2, -8, -10, 1], ![0, 8, 8, 1], ![3, 4, -12, 1], ![0, -6, -12, 1],
    ![1, -12, -6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative045_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative045Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative045_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative045Code
        oneTwoTwoUpgradeRepresentative045Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 045. -/
def oneTwoTwoUpgradeRepresentative045 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative045Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative045_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative045Witnesses
  checked := oneTwoTwoUpgradeRepresentative045_checked

/-- Escalation code for representative 046. -/
def oneTwoTwoUpgradeRepresentative046Code : OneTwoTwoUpgradeCode :=
  (6, 9, 11)

/-- Finite witness vectors for representative 046. -/
def oneTwoTwoUpgradeRepresentative046Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 0, 1, 1], ![0, 0, 2, 1], ![0, -4, 0, 1], ![1, 0, 3, 1],
    ![0, -4, 2, 1], ![0, 0, 4, 1], ![0, 4, 2, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative046_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative046Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative046_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative046Code
        oneTwoTwoUpgradeRepresentative046Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 046. -/
def oneTwoTwoUpgradeRepresentative046 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative046Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative046_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative046Witnesses
  checked := oneTwoTwoUpgradeRepresentative046_checked

/-- Escalation code for representative 047. -/
def oneTwoTwoUpgradeRepresentative047Code : OneTwoTwoUpgradeCode :=
  (6, 9, 12)

/-- Finite witness vectors for representative 047. -/
def oneTwoTwoUpgradeRepresentative047Witnesses : Fin 26 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, -2, -2, 1], ![0, -2, -4, 1], ![0, 2, -4, 1], ![1, 2, 2, 1],
    ![0, 4, 0, 1], ![1, -2, -6, 1], ![0, -2, 4, 1], ![0, 2, 4, 1], ![0, -6, -4, 1],
    ![1, -6, 2, 1], ![0, 0, -8, 1], ![0, 6, -4, 1], ![1, 0, 6, 1], ![0, -4, -8, 1],
    ![2, 2, 6, 1], ![0, 4, -8, 1], ![0, 6, 4, 1], ![0, 8, 0, 1], ![1, 0, -10, 1],
    ![2, -2, -10, 1], ![0, 0, 8, 1], ![1, -4, -10, 1], ![2, -10, -2, 1], ![0, -4, 8, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative047_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative047Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative047_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative047Code
        oneTwoTwoUpgradeRepresentative047Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 047. -/
def oneTwoTwoUpgradeRepresentative047 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative047Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative047_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative047Witnesses
  checked := oneTwoTwoUpgradeRepresentative047_checked

/-- Escalation code for representative 048. -/
def oneTwoTwoUpgradeRepresentative048Code : OneTwoTwoUpgradeCode :=
  (6, 9, 13)

/-- Finite witness vectors for representative 048. -/
def oneTwoTwoUpgradeRepresentative048Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![3, -2, -3, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative048_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative048Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative048_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative048Code
        oneTwoTwoUpgradeRepresentative048Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 048. -/
def oneTwoTwoUpgradeRepresentative048 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative048Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative048_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative048Witnesses
  checked := oneTwoTwoUpgradeRepresentative048_checked

/-- Escalation code for representative 049. -/
def oneTwoTwoUpgradeRepresentative049Code : OneTwoTwoUpgradeCode :=
  (6, 9, 14)

/-- Finite witness vectors for representative 049. -/
def oneTwoTwoUpgradeRepresentative049Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative049_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative049Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative049_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative049Code
        oneTwoTwoUpgradeRepresentative049Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 049. -/
def oneTwoTwoUpgradeRepresentative049 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative049Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative049_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative049Witnesses
  checked := oneTwoTwoUpgradeRepresentative049_checked

/-- Escalation code for representative 050. -/
def oneTwoTwoUpgradeRepresentative050Code : OneTwoTwoUpgradeCode :=
  (6, 10, 10)

/-- Finite witness vectors for representative 050. -/
def oneTwoTwoUpgradeRepresentative050Witnesses : Fin 37 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, -3, 1], ![0, -2, 2, 1], ![1, -2, -4, 1], ![0, 1, 3, 1],
    ![0, 1, -5, 1], ![1, -2, 4, 1], ![0, -2, -6, 1], ![0, -1, 5, 1], ![1, 1, 5, 1],
    ![2, -3, 5, 1], ![0, 4, 4, 1], ![2, 0, 6, 1], ![0, 0, -8, 1], ![0, -5, -7, 1],
    ![1, -1, 7, 1], ![0, -3, 7, 1], ![1, -1, -9, 1], ![0, -3, -9, 1], ![0, 0, 8, 1],
    ![1, -6, -8, 1], ![1, 2, 8, 1], ![2, 0, -10, 1], ![0, 2, -10, 1], ![1, -4, -10, 1],
    ![0, 5, -9, 1], ![0, -1, -11, 1], ![0, 3, 9, 1], ![0, -5, 9, 1], ![0, -2, 10, 1],
    ![1, 7, 7, 1], ![2, 6, 8, 1], ![0, -8, 8, 1], ![3, 0, -12, 1], ![0, -4, -12, 1],
    ![0, 1, 11, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative050_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative050Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative050_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative050Code
        oneTwoTwoUpgradeRepresentative050Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 050. -/
def oneTwoTwoUpgradeRepresentative050 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative050Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative050_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative050Witnesses
  checked := oneTwoTwoUpgradeRepresentative050_checked

/-- Escalation code for representative 051. -/
def oneTwoTwoUpgradeRepresentative051Code : OneTwoTwoUpgradeCode :=
  (6, 10, 11)

/-- Finite witness vectors for representative 051. -/
def oneTwoTwoUpgradeRepresentative051Witnesses : Fin 30 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, 1, 1], ![0, 0, 2, 1], ![2, -2, 2, 1], ![0, -2, 3, 1],
    ![4, 2, 1, 1], ![0, 0, 4, 1], ![1, -6, 0, 1], ![1, 2, 4, 1], ![0, -2, 5, 1],
    ![2, 4, 3, 1], ![0, 6, -1, 1], ![0, 0, 6, 1], ![0, -8, 0, 1], ![1, 2, 6, 1],
    ![0, 6, 3, 1], ![0, -2, 7, 1], ![1, -8, 3, 1], ![2, 6, 4, 1], ![0, -8, 4, 1],
    ![0, 0, -10, 1], ![0, 8, 2, 1], ![0, -10, 1, 1], ![1, 8, 3, 1], ![2, 6, 6, 1],
    ![0, -2, 9, 1], ![7, -8, 4, 1], ![0, 6, 7, 1], ![1, 8, 5, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative051_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative051Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative051_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative051Code
        oneTwoTwoUpgradeRepresentative051Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 051. -/
def oneTwoTwoUpgradeRepresentative051 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative051Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative051_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative051Witnesses
  checked := oneTwoTwoUpgradeRepresentative051_checked

/-- Escalation code for representative 052. -/
def oneTwoTwoUpgradeRepresentative052Code : OneTwoTwoUpgradeCode :=
  (6, 10, 12)

/-- Finite witness vectors for representative 052. -/
def oneTwoTwoUpgradeRepresentative052Witnesses : Fin 21 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, -3, 1], ![0, -3, 1, 1], ![0, -1, -5, 1], ![0, -1, 3, 1],
    ![1, 1, 3, 1], ![2, 0, -6, 1], ![0, 2, -6, 1], ![1, -1, -7, 1], ![0, -3, -7, 1],
    ![0, 1, 5, 1], ![0, 0, -8, 1], ![0, 4, 4, 1], ![0, -2, 6, 1], ![1, -5, 5, 1],
    ![3, -4, -8, 1], ![0, 5, -7, 1], ![4, -1, -9, 1], ![0, 3, -9, 1], ![0, -2, -10, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative052_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative052Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative052_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative052Code
        oneTwoTwoUpgradeRepresentative052Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 052. -/
def oneTwoTwoUpgradeRepresentative052 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative052Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative052_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative052Witnesses
  checked := oneTwoTwoUpgradeRepresentative052_checked

/-- Escalation code for representative 053. -/
def oneTwoTwoUpgradeRepresentative053Code : OneTwoTwoUpgradeCode :=
  (6, 10, 13)

/-- Finite witness vectors for representative 053. -/
def oneTwoTwoUpgradeRepresentative053Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![0, -4, -1, 1], ![1, -2, -5, 1], ![3, 0, -5, 1],
    ![0, -4, -5, 1], ![3, 0, 3, 1], ![0, 0, -7, 1], ![0, 4, -5, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative053_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative053Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative053_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative053Code
        oneTwoTwoUpgradeRepresentative053Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 053. -/
def oneTwoTwoUpgradeRepresentative053 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative053Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative053_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative053Witnesses
  checked := oneTwoTwoUpgradeRepresentative053_checked

/-- Escalation code for representative 054. -/
def oneTwoTwoUpgradeRepresentative054Code : OneTwoTwoUpgradeCode :=
  (6, 11, 11)

/-- Finite witness vectors for representative 054. -/
def oneTwoTwoUpgradeRepresentative054Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 0, 1, 1], ![0, 0, 2, 1], ![1, 1, 2, 1], ![0, 2, 2, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative054_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative054Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative054_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative054Code
        oneTwoTwoUpgradeRepresentative054Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 054. -/
def oneTwoTwoUpgradeRepresentative054 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative054Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative054_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative054Witnesses
  checked := oneTwoTwoUpgradeRepresentative054_checked

/-- Escalation code for representative 055. -/
def oneTwoTwoUpgradeRepresentative055Code : OneTwoTwoUpgradeCode :=
  (6, 11, 12)

/-- Finite witness vectors for representative 055. -/
def oneTwoTwoUpgradeRepresentative055Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, 0, 1], ![0, -1, 2, 1], ![0, 1, 2, 1], ![1, 3, 0, 1],
    ![0, -1, -6, 1], ![0, 1, -6, 1], ![2, -1, 4, 1], ![2, 1, 4, 1], ![0, 3, -6, 1],
    ![3, 2, 4, 1], ![0, 0, -8, 1], ![0, 6, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative055_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative055Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative055_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative055Code
        oneTwoTwoUpgradeRepresentative055Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 055. -/
def oneTwoTwoUpgradeRepresentative055 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative055Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative055_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative055Witnesses
  checked := oneTwoTwoUpgradeRepresentative055_checked

/-- Escalation code for representative 056. -/
def oneTwoTwoUpgradeRepresentative056Code : OneTwoTwoUpgradeCode :=
  (6, 11, 13)

/-- Finite witness vectors for representative 056. -/
def oneTwoTwoUpgradeRepresentative056Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative056_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative056Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative056_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative056Code
        oneTwoTwoUpgradeRepresentative056Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 056. -/
def oneTwoTwoUpgradeRepresentative056 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative056Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative056_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative056Witnesses
  checked := oneTwoTwoUpgradeRepresentative056_checked

/-- Escalation code for representative 057. -/
def oneTwoTwoUpgradeRepresentative057Code : OneTwoTwoUpgradeCode :=
  (6, 12, 12)

/-- Finite witness vectors for representative 057. -/
def oneTwoTwoUpgradeRepresentative057Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, -1, -3, 1], ![1, -3, -3, 1], ![0, -2, 2, 1], ![0, -4, -4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative057_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative057Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative057_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative057Code
        oneTwoTwoUpgradeRepresentative057Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 057. -/
def oneTwoTwoUpgradeRepresentative057 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative057Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative057_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative057Witnesses
  checked := oneTwoTwoUpgradeRepresentative057_checked

/-- Escalation code for representative 058. -/
def oneTwoTwoUpgradeRepresentative058Code : OneTwoTwoUpgradeCode :=
  (7, 7, 7)

/-- Finite witness vectors for representative 058. -/
def oneTwoTwoUpgradeRepresentative058Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 2, 2, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative058_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative058Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative058_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative058Code
        oneTwoTwoUpgradeRepresentative058Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 058. -/
def oneTwoTwoUpgradeRepresentative058 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative058Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative058_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative058Witnesses
  checked := oneTwoTwoUpgradeRepresentative058_checked

/-- Escalation code for representative 059. -/
def oneTwoTwoUpgradeRepresentative059Code : OneTwoTwoUpgradeCode :=
  (7, 7, 8)

/-- Finite witness vectors for representative 059. -/
def oneTwoTwoUpgradeRepresentative059Witnesses : Fin 48 → (Fin 4 → ℤ) :=
  ![![-1, 0, -1, 1], ![-1, 2, -1, 1], ![-1, 1, -3, 1], ![0, 3, -2, 1], ![-1, 3, -3, 1],
    ![2, 4, 0, 1], ![1, 0, -5, 1], ![-1, 1, 5, 1], ![-1, 5, -3, 1], ![-1, 3, 5, 1],
    ![0, 1, 6, 1], ![2, 1, 6, 1], ![0, 3, 6, 1], ![-1, 0, 7, 1], ![-1, 2, 7, 1],
    ![0, 0, -8, 1], ![-1, 8, -1, 1], ![-1, 4, 7, 1], ![0, 2, 8, 1], ![-1, 0, -9, 1],
    ![-1, 2, -9, 1], ![0, 4, 8, 1], ![-1, 6, 7, 1], ![-1, 4, -9, 1], ![0, 1, -10, 1],
    ![-1, 10, -1, 1], ![0, 3, -10, 1], ![-1, -9, 5, 1], ![-1, 6, -9, 1], ![-1, 1, -11, 1],
    ![0, 5, -10, 1], ![-1, 3, -11, 1], ![-1, -11, -3, 1], ![0, 8, 8, 1], ![1, 7, 9, 1],
    ![-1, 5, -11, 1], ![-1, 12, -1, 1], ![-1, -11, 5, 1], ![-1, 10, 7, 1], ![1, 12, 3, 1],
    ![0, 10, -8, 1], ![-1, 7, -11, 1], ![0, 10, 8, 1], ![0, -13, -2, 1], ![-1, 1, 13, 1],
    ![1, 4, -13, 1], ![-1, 3, 13, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative059_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative059Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative059_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative059Code
        oneTwoTwoUpgradeRepresentative059Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 059. -/
def oneTwoTwoUpgradeRepresentative059 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative059Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative059_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative059Witnesses
  checked := oneTwoTwoUpgradeRepresentative059_checked

/-- Escalation code for representative 060. -/
def oneTwoTwoUpgradeRepresentative060Code : OneTwoTwoUpgradeCode :=
  (7, 7, 9)

/-- Finite witness vectors for representative 060. -/
def oneTwoTwoUpgradeRepresentative060Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![2, 2, 0, 1], ![0, 0, -4, 1], ![0, 2, -4, 1],
    ![0, 0, 4, 1], ![0, 2, 4, 1], ![0, 4, -4, 1], ![2, 4, -4, 1], ![0, 4, 4, 1],
    ![2, 4, 4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative060_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative060Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative060_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative060Code
        oneTwoTwoUpgradeRepresentative060Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 060. -/
def oneTwoTwoUpgradeRepresentative060 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative060Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative060_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative060Witnesses
  checked := oneTwoTwoUpgradeRepresentative060_checked

/-- Escalation code for representative 061. -/
def oneTwoTwoUpgradeRepresentative061Code : OneTwoTwoUpgradeCode :=
  (7, 7, 10)

/-- Finite witness vectors for representative 061. -/
def oneTwoTwoUpgradeRepresentative061Witnesses : Fin 40 → (Fin 4 → ℤ) :=
  ![![-1, 1, -1, 1], ![-1, 0, -3, 1], ![-1, 2, -3, 1], ![2, 1, 2, 1], ![0, 3, 2, 1],
    ![-1, 4, -3, 1], ![-1, 5, -1, 1], ![0, 1, -6, 1], ![-1, 0, 5, 1], ![-1, 2, 5, 1],
    ![-1, 6, -3, 1], ![1, 2, -7, 1], ![-1, 4, 5, 1], ![0, 0, -8, 1], ![0, 2, -8, 1],
    ![-1, 1, 7, 1], ![0, 8, 0, 1], ![-1, 1, -9, 1], ![2, 4, -8, 1], ![-1, 3, -9, 1],
    ![-1, -9, -1, 1], ![-1, 5, 7, 1], ![0, 6, -8, 1], ![-1, 5, -9, 1], ![-1, 8, 5, 1],
    ![0, 10, 0, 1], ![-1, 0, -11, 1], ![-1, 2, -11, 1], ![0, 6, 8, 1], ![-1, 7, -9, 1],
    ![-1, 4, -11, 1], ![0, 3, 10, 1], ![0, -11, 2, 1], ![-1, 10, 5, 1], ![1, -11, 3, 1],
    ![-1, 6, -11, 1], ![0, 12, 0, 1], ![-1, -9, -9, 1], ![0, 10, -8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative061_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative061Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative061_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative061Code
        oneTwoTwoUpgradeRepresentative061Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 061. -/
def oneTwoTwoUpgradeRepresentative061 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative061Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative061_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative061Witnesses
  checked := oneTwoTwoUpgradeRepresentative061_checked

/-- Escalation code for representative 062. -/
def oneTwoTwoUpgradeRepresentative062Code : OneTwoTwoUpgradeCode :=
  (7, 7, 11)

/-- Finite witness vectors for representative 062. -/
def oneTwoTwoUpgradeRepresentative062Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative062_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative062Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative062_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative062Code
        oneTwoTwoUpgradeRepresentative062Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 062. -/
def oneTwoTwoUpgradeRepresentative062 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative062Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative062_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative062Witnesses
  checked := oneTwoTwoUpgradeRepresentative062_checked

/-- Escalation code for representative 063. -/
def oneTwoTwoUpgradeRepresentative063Code : OneTwoTwoUpgradeCode :=
  (7, 7, 12)

/-- Finite witness vectors for representative 063. -/
def oneTwoTwoUpgradeRepresentative063Witnesses : Fin 24 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, 1, 1, 1], ![0, 3, -2, 1], ![-1, 0, -5, 1], ![-1, 0, 3, 1],
    ![-1, 2, 3, 1], ![0, 5, -2, 1], ![-1, 4, -5, 1], ![-1, 1, -7, 1], ![0, 6, 0, 1],
    ![-1, 3, -7, 1], ![0, 0, -8, 1], ![-1, 6, -5, 1], ![-1, 6, 3, 1], ![-1, 5, -7, 1],
    ![0, 3, 6, 1], ![0, 8, 0, 1], ![1, 0, 7, 1], ![1, 2, 7, 1], ![-1, 8, -5, 1],
    ![-1, 7, -7, 1], ![-1, -9, 1, 1], ![0, 2, 8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative063_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative063Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative063_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative063Code
        oneTwoTwoUpgradeRepresentative063Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 063. -/
def oneTwoTwoUpgradeRepresentative063 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative063Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative063_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative063Witnesses
  checked := oneTwoTwoUpgradeRepresentative063_checked

/-- Escalation code for representative 064. -/
def oneTwoTwoUpgradeRepresentative064Code : OneTwoTwoUpgradeCode :=
  (7, 7, 13)

/-- Finite witness vectors for representative 064. -/
def oneTwoTwoUpgradeRepresentative064Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![0, 2, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative064_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative064Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative064_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative064Code
        oneTwoTwoUpgradeRepresentative064Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 064. -/
def oneTwoTwoUpgradeRepresentative064 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative064Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative064_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative064Witnesses
  checked := oneTwoTwoUpgradeRepresentative064_checked

/-- Escalation code for representative 065. -/
def oneTwoTwoUpgradeRepresentative065Code : OneTwoTwoUpgradeCode :=
  (7, 8, 8)

/-- Finite witness vectors for representative 065. -/
def oneTwoTwoUpgradeRepresentative065Witnesses : Fin 47 → (Fin 4 → ℤ) :=
  ![![-1, 0, -1, 1], ![-1, 1, -2, 1], ![0, -1, -3, 1], ![-1, 2, -3, 1], ![1, -1, -4, 1],
    ![1, -1, 4, 1], ![-1, 3, -4, 1], ![-1, 3, 4, 1], ![-1, 2, 5, 1], ![-1, -4, -5, 1],
    ![-1, 1, 6, 1], ![0, 2, 6, 1], ![-1, -2, -7, 1], ![-1, 0, 7, 1], ![0, 3, -7, 1],
    ![-1, -1, -8, 1], ![2, 0, -8, 1], ![-1, -1, 8, 1], ![0, -6, 6, 1], ![-1, 0, -9, 1],
    ![0, 5, 7, 1], ![-1, 6, -7, 1], ![-1, -2, 9, 1], ![1, 2, 9, 1], ![-1, 1, -10, 1],
    ![0, 2, -10, 1], ![0, 5, -9, 1], ![0, -2, 10, 1], ![-1, -3, 10, 1], ![0, -1, -11, 1],
    ![-1, 2, -11, 1], ![-1, 6, 9, 1], ![0, 1, 11, 1], ![-1, 5, 10, 1], ![-1, -8, -9, 1],
    ![-1, -4, 11, 1], ![-1, 4, 11, 1], ![-1, 3, -12, 1], ![0, -4, -12, 1],
    ![0, 4, -12, 1], ![-1, 3, 12, 1], ![0, 1, -13, 1], ![0, 4, 12, 1], ![-1, -5, 12, 1],
    ![-1, -4, -13, 1], ![-1, 2, 13, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative065_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative065Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative065_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative065Code
        oneTwoTwoUpgradeRepresentative065Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 065. -/
def oneTwoTwoUpgradeRepresentative065 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative065Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative065_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative065Witnesses
  checked := oneTwoTwoUpgradeRepresentative065_checked

/-- Escalation code for representative 066. -/
def oneTwoTwoUpgradeRepresentative066Code : OneTwoTwoUpgradeCode :=
  (7, 8, 9)

/-- Finite witness vectors for representative 066. -/
def oneTwoTwoUpgradeRepresentative066Witnesses : Fin 44 → (Fin 4 → ℤ) :=
  ![![-1, -1, 0, 1], ![1, -1, -2, 1], ![1, -1, 2, 1], ![-1, -1, -4, 1], ![-1, 3, 2, 1],
    ![-1, -1, 4, 1], ![-1, -5, -2, 1], ![-1, -5, 2, 1], ![1, -1, -6, 1], ![1, -5, -4, 1],
    ![-1, 3, -6, 1], ![0, -4, -6, 1], ![0, 4, -6, 1], ![-1, 3, 6, 1], ![-1, -1, -8, 1],
    ![0, 4, 6, 1], ![-1, -5, 6, 1], ![0, 8, 0, 1], ![-1, -1, 8, 1], ![-1, -9, 0, 1],
    ![0, -8, 4, 1], ![1, 3, 8, 1], ![-1, -9, -4, 1], ![1, -1, -10, 1], ![-1, -9, 4, 1],
    ![-1, 3, -10, 1], ![0, -4, -10, 1], ![-1, 7, -8, 1], ![-1, -5, -10, 1],
    ![0, -8, -8, 1], ![-1, 3, 10, 1], ![-1, 7, 8, 1], ![-1, 11, -2, 1], ![-1, -1, -12, 1],
    ![2, 0, -12, 1], ![0, 8, 8, 1], ![0, -12, 2, 1], ![-1, -9, 8, 1], ![0, 12, -2, 1],
    ![-1, -1, 12, 1], ![2, 0, 12, 1], ![-1, -13, -2, 1], ![-1, 11, 6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative066_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative066Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative066_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative066Code
        oneTwoTwoUpgradeRepresentative066Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 066. -/
def oneTwoTwoUpgradeRepresentative066 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative066Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative066_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative066Witnesses
  checked := oneTwoTwoUpgradeRepresentative066_checked

/-- Escalation code for representative 067. -/
def oneTwoTwoUpgradeRepresentative067Code : OneTwoTwoUpgradeCode :=
  (7, 8, 10)

/-- Finite witness vectors for representative 067. -/
def oneTwoTwoUpgradeRepresentative067Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  ![![-1, -1, 0, 1], ![-1, 0, -3, 1], ![-1, 1, 2, 1], ![0, 2, 2, 1], ![-1, -2, 3, 1],
    ![-1, -2, -5, 1], ![0, 3, 3, 1], ![-1, 1, -6, 1], ![-1, 0, 5, 1], ![0, -4, 4, 1],
    ![0, 1, -7, 1], ![-1, -5, 4, 1], ![0, -2, 6, 1], ![-1, -1, -8, 1], ![-1, 4, -7, 1],
    ![0, -1, 7, 1], ![-1, 2, 7, 1], ![0, -1, -9, 1], ![-1, 2, -9, 1], ![-1, -1, 8, 1],
    ![2, 0, 8, 1], ![0, 6, 6, 1], ![0, -2, -10, 1], ![-1, -3, -10, 1], ![0, 1, 9, 1],
    ![-1, -6, -9, 1], ![-1, 0, -11, 1], ![-1, -4, 9, 1], ![-1, 4, 9, 1], ![-1, 1, 10, 1],
    ![0, 2, 10, 1], ![0, 6, -10, 1], ![-1, 7, 8, 1], ![0, 5, -11, 1], ![-1, 3, -12, 1],
    ![-1, -2, 11, 1], ![0, 4, -12, 1], ![-1, -5, -12, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative067_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative067Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative067_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative067Code
        oneTwoTwoUpgradeRepresentative067Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 067. -/
def oneTwoTwoUpgradeRepresentative067 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative067Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative067_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative067Witnesses
  checked := oneTwoTwoUpgradeRepresentative067_checked

/-- Escalation code for representative 068. -/
def oneTwoTwoUpgradeRepresentative068Code : OneTwoTwoUpgradeCode :=
  (7, 8, 11)

/-- Finite witness vectors for representative 068. -/
def oneTwoTwoUpgradeRepresentative068Witnesses : Fin 32 → (Fin 4 → ℤ) :=
  ![![-1, -1, 0, 1], ![-1, 1, 1, 1], ![-1, -1, 2, 1], ![1, -3, 1, 1], ![-1, 1, 3, 1],
    ![0, 2, 3, 1], ![-1, -1, 4, 1], ![1, 5, -1, 1], ![0, -6, -1, 1], ![-1, 1, 5, 1],
    ![0, 2, 5, 1], ![-1, -7, -1, 1], ![-1, -1, 6, 1], ![-1, 7, 0, 1], ![3, -1, 6, 1],
    ![-1, -7, 3, 1], ![-1, 1, 7, 1], ![0, 2, 7, 1], ![1, -3, 7, 1], ![-1, 7, 4, 1],
    ![-1, -1, -10, 1], ![-1, -9, 2, 1], ![-1, 9, 1, 1], ![0, 8, 4, 1], ![0, -6, 7, 1],
    ![-1, 1, 9, 1], ![0, 2, 9, 1], ![-1, -7, 7, 1], ![2, -8, 6, 1], ![0, 8, 6, 1],
    ![-1, -1, -12, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative068_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative068Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative068_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative068Code
        oneTwoTwoUpgradeRepresentative068Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 068. -/
def oneTwoTwoUpgradeRepresentative068 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative068Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative068_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative068Witnesses
  checked := oneTwoTwoUpgradeRepresentative068_checked

/-- Escalation code for representative 069. -/
def oneTwoTwoUpgradeRepresentative069Code : OneTwoTwoUpgradeCode :=
  (7, 8, 12)

/-- Finite witness vectors for representative 069. -/
def oneTwoTwoUpgradeRepresentative069Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![-1, -1, 0, 1], ![-1, -2, -3, 1], ![-1, 2, 1, 1], ![-1, 0, -5, 1], ![-1, 0, 3, 1],
    ![0, -3, -5, 1], ![0, -2, -6, 1], ![-1, -3, -6, 1], ![0, -1, -7, 1], ![-1, 2, -7, 1],
    ![-1, -2, 5, 1], ![-1, -1, -8, 1], ![-1, -5, 4, 1], ![-1, 1, 6, 1], ![0, 2, 6, 1],
    ![0, 1, -9, 1], ![-1, -6, -7, 1], ![0, 1, 7, 1], ![-1, -4, -9, 1], ![-1, 1, -10, 1],
    ![-1, -4, 7, 1], ![-1, -1, 8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative069_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative069Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative069_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative069Code
        oneTwoTwoUpgradeRepresentative069Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 069. -/
def oneTwoTwoUpgradeRepresentative069 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative069Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative069_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative069Witnesses
  checked := oneTwoTwoUpgradeRepresentative069_checked

/-- Escalation code for representative 070. -/
def oneTwoTwoUpgradeRepresentative070Code : OneTwoTwoUpgradeCode :=
  (7, 8, 13)

/-- Finite witness vectors for representative 070. -/
def oneTwoTwoUpgradeRepresentative070Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![-1, -1, -3, 1], ![-1, -1, 1, 1], ![-1, 3, -1, 1], ![0, -4, -1, 1], ![0, 4, -1, 1],
    ![-1, 3, -5, 1], ![0, -4, -5, 1], ![-1, -1, -7, 1], ![-1, -5, -5, 1], ![0, 4, 3, 1],
    ![-1, -1, 5, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative070_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative070Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative070_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative070Code
        oneTwoTwoUpgradeRepresentative070Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 070. -/
def oneTwoTwoUpgradeRepresentative070 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative070Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative070_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative070Witnesses
  checked := oneTwoTwoUpgradeRepresentative070_checked

/-- Escalation code for representative 071. -/
def oneTwoTwoUpgradeRepresentative071Code : OneTwoTwoUpgradeCode :=
  (7, 9, 9)

end Freely290
