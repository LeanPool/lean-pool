/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch01

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.RegularTernaryTail

/-! # Universal positive truant-fourteen extensions of the 112 seed

The coefficient box has 2477 positive raw codes, covered by 226 signed
representatives. Each representative has a checked `diag(1,1,2,m)` subform
with `16 ∤ m`. Only the finite initial values congruent to 14 modulo 16
need additional witnesses; the regular 112 theorem supplies the others.
-/


@[expose] public section

namespace Freely290

/-- Finite witness vectors for representative 036. -/
def oneOneTwoUpgradeRepresentative036Witnesses : Fin 43 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![1, 2, 1, 1], ![0, 3, 2, 1], ![0, 1, 4, 1], ![0, 2, -6, 1],
    ![1, 7, -3, 1], ![1, 3, -7, 1], ![2, 1, -8, 1], ![0, 9, -4, 1], ![0, 5, -8, 1],
    ![0, 7, 6, 1], ![1, 5, -9, 1], ![0, 5, 8, 1], ![0, 11, -6, 1], ![0, 6, -10, 1],
    ![0, 2, 10, 1], ![0, 1, -12, 1], ![0, 15, -2, 1], ![2, 6, 10, 1], ![0, 16, 0, 1],
    ![1, 10, 9, 1], ![1, 15, 5, 1], ![0, 4, 12, 1], ![0, 3, -14, 1], ![0, 11, 10, 1],
    ![4, 11, 10, 1], ![1, 2, -15, 1], ![0, -1, 14, 1], ![1, 7, 13, 1], ![0, 0, -16, 1],
    ![0, 10, -14, 1], ![1, 0, 15, 1], ![2, 19, 6, 1], ![1, 0, -17, 1], ![3, 5, 15, 1],
    ![0, 0, 16, 1], ![2, 9, -16, 1], ![0, -1, -18, 1], ![0, 18, 10, 1], ![1, 21, 7, 1],
    ![0, 22, 6, 1], ![0, 21, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative036_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative036Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative036_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative036Code
        oneOneTwoUpgradeRepresentative036Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 036. -/
def oneOneTwoUpgradeRepresentative036 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative036Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative036_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative036Witnesses
  checked := oneOneTwoUpgradeRepresentative036_checked

/-- Escalation code for representative 037. -/
def oneOneTwoUpgradeRepresentative037Code : OneOneTwoUpgradeCode :=
  (7, 10, 14)

/-- Finite witness vectors for representative 037. -/
def oneOneTwoUpgradeRepresentative037Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![2, -1, 3, 1], ![0, 0, 4, 1], ![2, 6, 1, 1],
    ![0, 2, 5, 1], ![0, 0, 6, 1], ![2, 9, 0, 1], ![0, 10, -1, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative037_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative037Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative037_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative037Code
        oneOneTwoUpgradeRepresentative037Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 037. -/
def oneOneTwoUpgradeRepresentative037 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative037Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative037_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative037Witnesses
  checked := oneOneTwoUpgradeRepresentative037_checked

/-- Escalation code for representative 038. -/
def oneOneTwoUpgradeRepresentative038Code : OneOneTwoUpgradeCode :=
  (7, 10, 15)

/-- Finite witness vectors for representative 038. -/
def oneOneTwoUpgradeRepresentative038Witnesses : Fin 35 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, 2, 1], ![1, -1, 3, 1], ![1, 5, 1, 1], ![1, 0, -7, 1],
    ![0, 4, 4, 1], ![0, 6, -6, 1], ![0, 2, 6, 1], ![0, 5, -8, 1], ![1, 2, 7, 1],
    ![0, 2, -10, 1], ![0, 8, -8, 1], ![0, 12, -4, 1], ![0, 5, 8, 1], ![2, 7, -10, 1],
    ![2, 14, -2, 1], ![0, 4, -12, 1], ![1, -1, -13, 1], ![0, 15, 2, 1], ![0, 6, 10, 1],
    ![0, -1, -14, 1], ![0, 9, -12, 1], ![0, 1, 12, 1], ![1, 7, 11, 1], ![2, 10, 10, 1],
    ![2, 18, 2, 1], ![0, 19, -2, 1], ![0, 0, -16, 1], ![4, 0, -16, 1], ![1, 8, -15, 1],
    ![0, 3, 14, 1], ![1, 18, -9, 1], ![0, 20, 4, 1], ![0, 12, 12, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative038_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative038Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative038_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative038Code
        oneOneTwoUpgradeRepresentative038Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 038. -/
def oneOneTwoUpgradeRepresentative038 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative038Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative038_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative038Witnesses
  checked := oneOneTwoUpgradeRepresentative038_checked

/-- Escalation code for representative 039. -/
def oneOneTwoUpgradeRepresentative039Code : OneOneTwoUpgradeCode :=
  (7, 10, 16)

/-- Finite witness vectors for representative 039. -/
def oneOneTwoUpgradeRepresentative039Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![2, 1, 1, 1], ![2, 4, -3, 1], ![0, 4, -5, 1], ![0, 4, 3, 1],
    ![0, 0, 5, 1], ![0, 5, -7, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative039_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative039Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative039_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative039Code
        oneOneTwoUpgradeRepresentative039Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 039. -/
def oneOneTwoUpgradeRepresentative039 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative039Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative039_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative039Witnesses
  checked := oneOneTwoUpgradeRepresentative039_checked

/-- Escalation code for representative 040. -/
def oneOneTwoUpgradeRepresentative040Code : OneOneTwoUpgradeCode :=
  (7, 10, 17)

/-- Finite witness vectors for representative 040. -/
def oneOneTwoUpgradeRepresentative040Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 0, -5, 1], ![0, 2, 2, 1], ![0, 3, -6, 1], ![0, 1, 4, 1],
    ![1, 5, 3, 1], ![1, 2, 5, 1], ![0, -1, 6, 1], ![0, -1, -10, 1], ![2, 2, -10, 1],
    ![0, 8, -8, 1], ![0, 11, 2, 1], ![2, 1, 8, 1], ![0, 1, -12, 1], ![0, 5, 8, 1],
    ![0, 12, 4, 1], ![1, 9, 7, 1], ![0, 8, 8, 1], ![0, 3, 10, 1], ![0, 2, -14, 1],
    ![1, 0, 11, 1], ![1, 8, -13, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative040_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative040Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative040_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative040Code
        oneOneTwoUpgradeRepresentative040Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 040. -/
def oneOneTwoUpgradeRepresentative040 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative040Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative040_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative040Witnesses
  checked := oneOneTwoUpgradeRepresentative040_checked

/-- Escalation code for representative 041. -/
def oneOneTwoUpgradeRepresentative041Code : OneOneTwoUpgradeCode :=
  (7, 10, 18)

/-- Finite witness vectors for representative 041. -/
def oneOneTwoUpgradeRepresentative041Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, 3, -1, 1], ![0, 5, -2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative041_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative041Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative041_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative041Code
        oneOneTwoUpgradeRepresentative041Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 041. -/
def oneOneTwoUpgradeRepresentative041 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative041Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative041_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative041Witnesses
  checked := oneOneTwoUpgradeRepresentative041_checked

/-- Escalation code for representative 042. -/
def oneOneTwoUpgradeRepresentative042Code : OneOneTwoUpgradeCode :=
  (7, 10, 19)

/-- Finite witness vectors for representative 042. -/
def oneOneTwoUpgradeRepresentative042Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, -6, 1], ![1, 5, -3, 1], ![1, 6, -1, 1], ![1, 3, 3, 1],
    ![0, 6, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative042_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative042Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative042_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative042Code
        oneOneTwoUpgradeRepresentative042Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 042. -/
def oneOneTwoUpgradeRepresentative042 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative042Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative042_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative042Witnesses
  checked := oneOneTwoUpgradeRepresentative042_checked

/-- Escalation code for representative 043. -/
def oneOneTwoUpgradeRepresentative043Code : OneOneTwoUpgradeCode :=
  (7, 11, 10)

/-- Finite witness vectors for representative 043. -/
def oneOneTwoUpgradeRepresentative043Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -1, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative043_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative043Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative043_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative043Code
        oneOneTwoUpgradeRepresentative043Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 043. -/
def oneOneTwoUpgradeRepresentative043 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative043Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative043_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative043Witnesses
  checked := oneOneTwoUpgradeRepresentative043_checked

/-- Escalation code for representative 044. -/
def oneOneTwoUpgradeRepresentative044Code : OneOneTwoUpgradeCode :=
  (7, 11, 11)

/-- Finite witness vectors for representative 044. -/
def oneOneTwoUpgradeRepresentative044Witnesses : Fin 40 → (Fin 4 → ℤ) :=
  ![![0, -1, 1, 1], ![1, 0, -3, 1], ![0, -2, 4, 1], ![0, 2, 4, 1], ![1, -1, -6, 1],
    ![0, 7, 1, 1], ![0, 1, -7, 1], ![0, 3, -7, 1], ![1, 9, 2, 1], ![1, 7, -6, 1],
    ![3, 6, -7, 1], ![0, 1, 9, 1], ![0, 3, 9, 1], ![0, 9, -7, 1], ![0, 13, 1, 1],
    ![2, 1, -11, 1], ![0, 11, -7, 1], ![0, -2, -12, 1], ![0, 2, -12, 1], ![2, 0, 12, 1],
    ![0, 16, 0, 1], ![0, 6, -12, 1], ![1, 0, 13, 1], ![1, 17, 2, 1], ![1, 1, -14, 1],
    ![1, 3, -14, 1], ![0, 10, -12, 1], ![0, -1, -15, 1], ![0, 17, -7, 1], ![3, 7, -14, 1],
    ![0, 5, -15, 1], ![0, 0, -16, 1], ![0, 7, -15, 1], ![0, 0, 16, 1], ![1, 11, -14, 1],
    ![0, 4, 16, 1], ![1, 10, -15, 1], ![0, -1, 17, 1], ![0, 19, 9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative044_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative044Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative044_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative044Code
        oneOneTwoUpgradeRepresentative044Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 044. -/
def oneOneTwoUpgradeRepresentative044 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative044Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative044_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative044Witnesses
  checked := oneOneTwoUpgradeRepresentative044_checked

/-- Escalation code for representative 045. -/
def oneOneTwoUpgradeRepresentative045Code : OneOneTwoUpgradeCode :=
  (7, 11, 12)

/-- Finite witness vectors for representative 045. -/
def oneOneTwoUpgradeRepresentative045Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, -2, -2, 1], ![0, 2, -2, 1], ![0, 4, 0, 1], ![2, 4, 2, 1], ![0, 6, -2, 1],
    ![0, -2, 6, 1], ![0, 2, 6, 1], ![0, 0, -8, 1], ![2, 2, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative045_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative045Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative045_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative045Code
        oneOneTwoUpgradeRepresentative045Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 045. -/
def oneOneTwoUpgradeRepresentative045 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative045Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative045_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative045Witnesses
  checked := oneOneTwoUpgradeRepresentative045_checked

/-- Escalation code for representative 046. -/
def oneOneTwoUpgradeRepresentative046Code : OneOneTwoUpgradeCode :=
  (7, 11, 13)

/-- Finite witness vectors for representative 046. -/
def oneOneTwoUpgradeRepresentative046Witnesses : Fin 36 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -4, 1], ![0, -1, -5, 1], ![0, 3, 3, 1], ![2, 6, 0, 1],
    ![0, 5, -5, 1], ![0, 8, 0, 1], ![0, 7, -5, 1], ![2, 1, 7, 1], ![0, 9, 3, 1],
    ![0, 10, -4, 1], ![1, 1, -10, 1], ![0, 11, 3, 1], ![1, 9, 6, 1], ![1, 13, -2, 1],
    ![2, 9, 7, 1], ![0, 13, -5, 1], ![0, -1, 11, 1], ![1, 2, 11, 1], ![0, 1, -13, 1],
    ![0, -2, 12, 1], ![0, 2, 12, 1], ![0, 7, 11, 1], ![2, 16, 4, 1], ![0, 6, 12, 1],
    ![2, 18, 0, 1], ![0, 9, -13, 1], ![1, -1, 14, 1], ![1, 17, 6, 1], ![0, 0, -16, 1],
    ![0, 20, 0, 1], ![0, 4, -16, 1], ![1, 7, 14, 1], ![1, 0, -17, 1], ![2, 5, 15, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative046_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative046Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative046_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative046Code
        oneOneTwoUpgradeRepresentative046Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 046. -/
def oneOneTwoUpgradeRepresentative046 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative046Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative046_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative046Witnesses
  checked := oneOneTwoUpgradeRepresentative046_checked

/-- Escalation code for representative 047. -/
def oneOneTwoUpgradeRepresentative047Code : OneOneTwoUpgradeCode :=
  (7, 11, 14)

/-- Finite witness vectors for representative 047. -/
def oneOneTwoUpgradeRepresentative047Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative047_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative047Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative047_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative047Code
        oneOneTwoUpgradeRepresentative047Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 047. -/
def oneOneTwoUpgradeRepresentative047 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative047Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative047_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative047Witnesses
  checked := oneOneTwoUpgradeRepresentative047_checked

/-- Escalation code for representative 048. -/
def oneOneTwoUpgradeRepresentative048Code : OneOneTwoUpgradeCode :=
  (7, 11, 15)

/-- Finite witness vectors for representative 048. -/
def oneOneTwoUpgradeRepresentative048Witnesses : Fin 28 → (Fin 4 → ℤ) :=
  ![![0, -1, -3, 1], ![1, -1, 2, 1], ![0, 4, 0, 1], ![0, -2, 4, 1], ![0, 2, 4, 1],
    ![0, 1, 5, 1], ![0, 3, 5, 1], ![0, 6, 4, 1], ![2, 9, 1, 1], ![1, 10, -3, 1],
    ![1, 8, -7, 1], ![2, 11, 1, 1], ![0, 1, -11, 1], ![0, 3, -11, 1], ![0, -2, -12, 1],
    ![0, 2, -12, 1], ![1, 1, 10, 1], ![1, 3, 10, 1], ![0, 6, -12, 1], ![0, 9, -11, 1],
    ![0, 16, 0, 1], ![2, 16, -4, 1], ![0, 11, -11, 1], ![0, 10, -12, 1], ![1, 16, -7, 1],
    ![0, -1, 13, 1], ![1, 2, 13, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative048_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative048Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative048_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative048Code
        oneOneTwoUpgradeRepresentative048Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 048. -/
def oneOneTwoUpgradeRepresentative048 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative048Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative048_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative048Witnesses
  checked := oneOneTwoUpgradeRepresentative048_checked

/-- Escalation code for representative 049. -/
def oneOneTwoUpgradeRepresentative049Code : OneOneTwoUpgradeCode :=
  (7, 11, 16)

/-- Finite witness vectors for representative 049. -/
def oneOneTwoUpgradeRepresentative049Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, -2, -5, 1], ![0, -2, 3, 1], ![0, 2, 3, 1], ![2, 6, -3, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative049_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative049Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative049_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative049Code
        oneOneTwoUpgradeRepresentative049Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 049. -/
def oneOneTwoUpgradeRepresentative049 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative049Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative049_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative049Witnesses
  checked := oneOneTwoUpgradeRepresentative049_checked

/-- Escalation code for representative 050. -/
def oneOneTwoUpgradeRepresentative050Code : OneOneTwoUpgradeCode :=
  (7, 11, 17)

/-- Finite witness vectors for representative 050. -/
def oneOneTwoUpgradeRepresentative050Witnesses : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -2, -4, 1], ![0, 2, -4, 1], ![0, 4, 0, 1], ![1, 4, -5, 1], ![0, 6, -4, 1],
    ![3, 4, 3, 1], ![0, -1, -9, 1], ![0, 9, -1, 1], ![1, -1, -10, 1], ![0, -1, 7, 1],
    ![0, 11, -1, 1], ![0, 7, -9, 1], ![0, 5, 7, 1], ![1, 6, 7, 1], ![0, 7, 7, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative050_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative050Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative050_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative050Code
        oneOneTwoUpgradeRepresentative050Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 050. -/
def oneOneTwoUpgradeRepresentative050 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative050Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative050_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative050Witnesses
  checked := oneOneTwoUpgradeRepresentative050_checked

/-- Escalation code for representative 051. -/
def oneOneTwoUpgradeRepresentative051Code : OneOneTwoUpgradeCode :=
  (7, 11, 18)

/-- Finite witness vectors for representative 051. -/
def oneOneTwoUpgradeRepresentative051Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative051_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative051Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative051_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative051Code
        oneOneTwoUpgradeRepresentative051Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 051. -/
def oneOneTwoUpgradeRepresentative051 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative051Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative051_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative051Witnesses
  checked := oneOneTwoUpgradeRepresentative051_checked

/-- Escalation code for representative 052. -/
def oneOneTwoUpgradeRepresentative052Code : OneOneTwoUpgradeCode :=
  (7, 12, 10)

/-- Finite witness vectors for representative 052. -/
def oneOneTwoUpgradeRepresentative052Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 1, 1], ![0, 0, 4, 1], ![2, -2, 5, 1], ![0, 2, 5, 1],
    ![4, 2, 5, 1], ![0, 3, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative052_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative052Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative052_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative052Code
        oneOneTwoUpgradeRepresentative052Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 052. -/
def oneOneTwoUpgradeRepresentative052 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative052Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative052_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative052Witnesses
  checked := oneOneTwoUpgradeRepresentative052_checked

/-- Escalation code for representative 053. -/
def oneOneTwoUpgradeRepresentative053Code : OneOneTwoUpgradeCode :=
  (7, 12, 11)

/-- Finite witness vectors for representative 053. -/
def oneOneTwoUpgradeRepresentative053Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![0, -2, -2, 1], ![0, 1, 2, 1], ![0, -1, 4, 1], ![3, -2, -5, 1], ![0, 4, -4, 1],
    ![0, 2, -6, 1], ![1, 5, -5, 1], ![0, 7, -4, 1], ![0, 5, 6, 1], ![0, 3, -8, 1],
    ![0, 3, 8, 1], ![0, 11, 0, 1], ![0, 9, -6, 1], ![1, 4, 9, 1], ![0, 2, 10, 1],
    ![0, 5, -10, 1], ![0, 6, -10, 1], ![0, -1, -12, 1], ![1, 14, 3, 1], ![1, 5, 11, 1],
    ![1, -2, -13, 1], ![0, 4, 12, 1], ![1, 0, 13, 1], ![2, 16, -4, 1], ![0, 1, -14, 1],
    ![0, -2, 14, 1], ![1, 18, -1, 1], ![1, -1, -15, 1], ![2, 6, -14, 1], ![3, 8, 13, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative053_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative053Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative053_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative053Code
        oneOneTwoUpgradeRepresentative053Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 053. -/
def oneOneTwoUpgradeRepresentative053 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative053Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative053_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative053Witnesses
  checked := oneOneTwoUpgradeRepresentative053_checked

/-- Escalation code for representative 054. -/
def oneOneTwoUpgradeRepresentative054Code : OneOneTwoUpgradeCode :=
  (7, 12, 12)

/-- Finite witness vectors for representative 054. -/
def oneOneTwoUpgradeRepresentative054Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![2, 0, 2, 1], ![2, 3, -2, 1], ![0, 3, -4, 1], ![0, 3, 4, 1],
    ![0, -1, 6, 1], ![0, 4, -6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative054_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative054Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative054_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative054Code
        oneOneTwoUpgradeRepresentative054Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 054. -/
def oneOneTwoUpgradeRepresentative054 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative054Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative054_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative054Witnesses
  checked := oneOneTwoUpgradeRepresentative054_checked

/-- Escalation code for representative 055. -/
def oneOneTwoUpgradeRepresentative055Code : OneOneTwoUpgradeCode :=
  (7, 12, 13)

/-- Finite witness vectors for representative 055. -/
def oneOneTwoUpgradeRepresentative055Witnesses : Fin 27 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, -4, 1], ![1, -1, -5, 1], ![0, -2, -6, 1], ![0, 5, 2, 1],
    ![0, 4, 4, 1], ![0, 1, 6, 1], ![1, 7, 3, 1], ![0, 3, -8, 1], ![1, 3, 7, 1],
    ![1, 3, -9, 1], ![0, 1, -10, 1], ![1, 9, 5, 1], ![0, 8, -8, 1], ![0, -2, 10, 1],
    ![0, 10, 6, 1], ![0, 8, 8, 1], ![1, -1, 11, 1], ![0, 4, -12, 1], ![2, 15, 0, 1],
    ![0, -1, 12, 1], ![0, 7, -12, 1], ![2, 3, 12, 1], ![2, 2, -14, 1], ![1, 1, 13, 1],
    ![0, 5, -14, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative055_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative055Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative055_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative055Code
        oneOneTwoUpgradeRepresentative055Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 055. -/
def oneOneTwoUpgradeRepresentative055 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative055Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative055_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative055Witnesses
  checked := oneOneTwoUpgradeRepresentative055_checked

/-- Escalation code for representative 056. -/
def oneOneTwoUpgradeRepresentative056Code : OneOneTwoUpgradeCode :=
  (7, 12, 14)

/-- Finite witness vectors for representative 056. -/
def oneOneTwoUpgradeRepresentative056Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, -2, 1, 1], ![0, 0, 2, 1], ![4, 0, 2, 1], ![0, 0, 4, 1], ![0, -2, 5, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative056_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative056Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative056_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative056Code
        oneOneTwoUpgradeRepresentative056Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 056. -/
def oneOneTwoUpgradeRepresentative056 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative056Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative056_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative056Witnesses
  checked := oneOneTwoUpgradeRepresentative056_checked

/-- Escalation code for representative 057. -/
def oneOneTwoUpgradeRepresentative057Code : OneOneTwoUpgradeCode :=
  (7, 12, 15)

/-- Finite witness vectors for representative 057. -/
def oneOneTwoUpgradeRepresentative057Witnesses : Fin 19 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, -2, 2, 1], ![0, 2, 2, 1], ![0, -1, 4, 1], ![0, 6, -2, 1],
    ![2, 3, 4, 1], ![0, -2, 6, 1], ![0, 3, -8, 1], ![1, -2, 7, 1], ![0, -2, -10, 1],
    ![1, 7, 5, 1], ![0, 11, 0, 1], ![0, 3, 8, 1], ![1, 0, 9, 1], ![0, -1, -12, 1],
    ![1, 11, -7, 1], ![0, 1, 10, 1], ![0, 8, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative057_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative057Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative057_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative057Code
        oneOneTwoUpgradeRepresentative057Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 057. -/
def oneOneTwoUpgradeRepresentative057 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative057Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative057_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative057Witnesses
  checked := oneOneTwoUpgradeRepresentative057_checked

/-- Escalation code for representative 058. -/
def oneOneTwoUpgradeRepresentative058Code : OneOneTwoUpgradeCode :=
  (7, 12, 16)

/-- Finite witness vectors for representative 058. -/
def oneOneTwoUpgradeRepresentative058Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, -1, -5, 1], ![0, -1, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative058_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative058Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative058_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative058Code
        oneOneTwoUpgradeRepresentative058Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 058. -/
def oneOneTwoUpgradeRepresentative058 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative058Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative058_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative058Witnesses
  checked := oneOneTwoUpgradeRepresentative058_checked

/-- Escalation code for representative 059. -/
def oneOneTwoUpgradeRepresentative059Code : OneOneTwoUpgradeCode :=
  (7, 12, 17)

/-- Finite witness vectors for representative 059. -/
def oneOneTwoUpgradeRepresentative059Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, -1, -4, 1], ![0, -2, 2, 1], ![1, 4, -1, 1], ![1, 5, -3, 1], ![1, 2, -7, 1],
    ![0, 5, -6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative059_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative059Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative059_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative059Code
        oneOneTwoUpgradeRepresentative059Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 059. -/
def oneOneTwoUpgradeRepresentative059 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative059Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative059_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative059Witnesses
  checked := oneOneTwoUpgradeRepresentative059_checked

/-- Escalation code for representative 060. -/
def oneOneTwoUpgradeRepresentative060Code : OneOneTwoUpgradeCode :=
  (7, 13, 10)

/-- Finite witness vectors for representative 060. -/
def oneOneTwoUpgradeRepresentative060Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, -2, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative060_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative060Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative060_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative060Code
        oneOneTwoUpgradeRepresentative060Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 060. -/
def oneOneTwoUpgradeRepresentative060 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative060Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative060_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative060Witnesses
  checked := oneOneTwoUpgradeRepresentative060_checked

/-- Escalation code for representative 061. -/
def oneOneTwoUpgradeRepresentative061Code : OneOneTwoUpgradeCode :=
  (7, 13, 11)

/-- Finite witness vectors for representative 061. -/
def oneOneTwoUpgradeRepresentative061Witnesses : Fin 20 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, 3, 1], ![1, -1, 4, 1], ![0, 3, 3, 1], ![1, 3, 4, 1],
    ![2, 4, 4, 1], ![0, -3, 7, 1], ![0, -2, -8, 1], ![0, -2, 8, 1], ![0, -3, -9, 1],
    ![0, 1, -9, 1], ![0, 4, 8, 1], ![0, 6, -8, 1], ![0, 5, -9, 1], ![1, -2, -11, 1],
    ![0, 9, 7, 1], ![1, 9, -8, 1], ![1, -1, -12, 1], ![0, 9, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative061_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative061Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative061_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative061Code
        oneOneTwoUpgradeRepresentative061Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 061. -/
def oneOneTwoUpgradeRepresentative061 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative061Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative061_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative061Witnesses
  checked := oneOneTwoUpgradeRepresentative061_checked

/-- Escalation code for representative 062. -/
def oneOneTwoUpgradeRepresentative062Code : OneOneTwoUpgradeCode :=
  (7, 13, 12)

/-- Finite witness vectors for representative 062. -/
def oneOneTwoUpgradeRepresentative062Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -4, 1], ![0, -2, 4, 1], ![1, 1, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative062_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative062Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative062_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative062Code
        oneOneTwoUpgradeRepresentative062Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 062. -/
def oneOneTwoUpgradeRepresentative062 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative062Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative062_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative062Witnesses
  checked := oneOneTwoUpgradeRepresentative062_checked

/-- Escalation code for representative 063. -/
def oneOneTwoUpgradeRepresentative063Code : OneOneTwoUpgradeCode :=
  (7, 13, 13)

/-- Finite witness vectors for representative 063. -/
def oneOneTwoUpgradeRepresentative063Witnesses : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -3, -3, 1], ![0, 1, -3, 1], ![0, 3, 1, 1], ![1, 3, -4, 1], ![0, 5, -3, 1],
    ![3, 3, 4, 1], ![0, -2, -8, 1], ![0, 8, 0, 1], ![1, -2, -9, 1], ![0, -2, 8, 1],
    ![0, 10, 0, 1], ![0, 6, -8, 1], ![0, 4, 8, 1], ![1, 5, 8, 1], ![0, 6, 8, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative063_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative063Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative063_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative063Code
        oneOneTwoUpgradeRepresentative063Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 063. -/
def oneOneTwoUpgradeRepresentative063 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative063Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative063_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative063Witnesses
  checked := oneOneTwoUpgradeRepresentative063_checked

/-- Escalation code for representative 064. -/
def oneOneTwoUpgradeRepresentative064Code : OneOneTwoUpgradeCode :=
  (7, 13, 14)

/-- Finite witness vectors for representative 064. -/
def oneOneTwoUpgradeRepresentative064Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative064_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative064Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative064_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative064Code
        oneOneTwoUpgradeRepresentative064Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 064. -/
def oneOneTwoUpgradeRepresentative064 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative064Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative064_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative064Witnesses
  checked := oneOneTwoUpgradeRepresentative064_checked

/-- Escalation code for representative 065. -/
def oneOneTwoUpgradeRepresentative065Code : OneOneTwoUpgradeCode :=
  (7, 13, 15)

/-- Finite witness vectors for representative 065. -/
def oneOneTwoUpgradeRepresentative065Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -3, -5, 1], ![0, 1, -5, 1], ![1, -1, 4, 1], ![1, 0, -7, 1],
    ![0, -2, -8, 1], ![1, 1, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative065_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative065Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative065_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative065Code
        oneOneTwoUpgradeRepresentative065Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 065. -/
def oneOneTwoUpgradeRepresentative065 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative065Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative065_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative065Witnesses
  checked := oneOneTwoUpgradeRepresentative065_checked

/-- Escalation code for representative 066. -/
def oneOneTwoUpgradeRepresentative066Code : OneOneTwoUpgradeCode :=
  (7, 13, 16)

/-- Finite witness vectors for representative 066. -/
def oneOneTwoUpgradeRepresentative066Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative066_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative066Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative066_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative066Code
        oneOneTwoUpgradeRepresentative066Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 066. -/
def oneOneTwoUpgradeRepresentative066 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative066Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative066_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative066Witnesses
  checked := oneOneTwoUpgradeRepresentative066_checked

/-- Escalation code for representative 067. -/
def oneOneTwoUpgradeRepresentative067Code : OneOneTwoUpgradeCode :=
  (7, 14, 10)

/-- Finite witness vectors for representative 067. -/
def oneOneTwoUpgradeRepresentative067Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative067_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative067Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative067_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative067Code
        oneOneTwoUpgradeRepresentative067Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 067. -/
def oneOneTwoUpgradeRepresentative067 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative067Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative067_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative067Witnesses
  checked := oneOneTwoUpgradeRepresentative067_checked

/-- Escalation code for representative 068. -/
def oneOneTwoUpgradeRepresentative068Code : OneOneTwoUpgradeCode :=
  (7, 14, 11)

/-- Finite witness vectors for representative 068. -/
def oneOneTwoUpgradeRepresentative068Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, -2, 2, 1], ![0, -3, -4, 1], ![1, 3, -1, 1], ![1, 4, 1, 1], ![1, 1, 5, 1],
    ![0, 4, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative068_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative068Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative068_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative068Code
        oneOneTwoUpgradeRepresentative068Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 068. -/
def oneOneTwoUpgradeRepresentative068 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative068Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative068_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative068Witnesses
  checked := oneOneTwoUpgradeRepresentative068_checked

/-- Escalation code for representative 069. -/
def oneOneTwoUpgradeRepresentative069Code : OneOneTwoUpgradeCode :=
  (7, 14, 12)

/-- Finite witness vectors for representative 069. -/
def oneOneTwoUpgradeRepresentative069Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, -3, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative069_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative069Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative069_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative069Code
        oneOneTwoUpgradeRepresentative069Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 069. -/
def oneOneTwoUpgradeRepresentative069 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative069Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative069_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative069Witnesses
  checked := oneOneTwoUpgradeRepresentative069_checked

/-- Escalation code for representative 070. -/
def oneOneTwoUpgradeRepresentative070Code : OneOneTwoUpgradeCode :=
  (7, 14, 13)

/-- Finite witness vectors for representative 070. -/
def oneOneTwoUpgradeRepresentative070Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -3, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative070_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative070Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative070_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative070Code
        oneOneTwoUpgradeRepresentative070Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 070. -/
def oneOneTwoUpgradeRepresentative070 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative070Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative070_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative070Witnesses
  checked := oneOneTwoUpgradeRepresentative070_checked

/-- Escalation code for representative 071. -/
def oneOneTwoUpgradeRepresentative071Code : OneOneTwoUpgradeCode :=
  (8, 8, 10)

/-- Finite witness vectors for representative 071. -/
def oneOneTwoUpgradeRepresentative071Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 2, 2, 1], ![0, 0, 4, 1], ![0, 5, 3, 1], ![0, 7, 2, 1],
    ![0, 5, 5, 1], ![2, 8, 3, 1], ![0, 10, 1, 1], ![0, 0, 8, 1], ![0, 8, 6, 1],
    ![0, 10, 5, 1], ![1, 3, -9, 1], ![0, 5, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative071_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative071Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative071_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative071Code
        oneOneTwoUpgradeRepresentative071Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 071. -/
def oneOneTwoUpgradeRepresentative071 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative071Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative071_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative071Witnesses
  checked := oneOneTwoUpgradeRepresentative071_checked

/-- Escalation code for representative 072. -/
def oneOneTwoUpgradeRepresentative072Code : OneOneTwoUpgradeCode :=
  (8, 8, 11)

/-- Finite witness vectors for representative 072. -/
def oneOneTwoUpgradeRepresentative072Witnesses : Fin 54 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 2, 1], ![1, 1, -4, 1], ![0, 3, 4, 1], ![1, 7, -2, 1],
    ![0, 1, 6, 1], ![0, 5, -6, 1], ![1, 10, 0, 1], ![1, 2, -8, 1], ![1, 2, 8, 1],
    ![0, 11, -4, 1], ![0, 7, -8, 1], ![0, 1, -10, 1], ![0, 8, 8, 1], ![1, 3, 10, 1],
    ![0, 5, 10, 1], ![2, 15, 2, 1], ![0, 16, 0, 1], ![0, 3, -12, 1], ![1, 1, 12, 1],
    ![0, 4, 12, 1], ![1, 17, -4, 1], ![0, 18, 2, 1], ![1, 9, -12, 1], ![0, 2, -14, 1],
    ![0, 14, -10, 1], ![0, 19, 4, 1], ![0, 11, 12, 1], ![0, 6, 14, 1], ![1, 7, 14, 1],
    ![1, 8, 14, 1], ![0, 0, -16, 1], ![0, 22, -2, 1], ![0, 0, 16, 1], ![1, 22, 4, 1],
    ![0, 13, -14, 1], ![2, 6, 16, 1], ![1, 19, 10, 1], ![1, 10, -16, 1], ![2, 9, 16, 1],
    ![1, 10, 16, 1], ![0, 19, -12, 1], ![0, 2, 18, 1], ![0, 23, 8, 1], ![1, 8, -18, 1],
    ![0, 9, -18, 1], ![0, 15, -16, 1], ![3, 10, -18, 1], ![0, 15, 16, 1], ![0, 27, -4, 1],
    ![0, 4, -20, 1], ![2, 5, -20, 1], ![0, 3, 20, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative072_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative072Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative072_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative072Code
        oneOneTwoUpgradeRepresentative072Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 072. -/
def oneOneTwoUpgradeRepresentative072 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative072Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative072_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative072Witnesses
  checked := oneOneTwoUpgradeRepresentative072_checked

/-- Escalation code for representative 073. -/
def oneOneTwoUpgradeRepresentative073Code : OneOneTwoUpgradeCode :=
  (8, 8, 12)

/-- Finite witness vectors for representative 073. -/
def oneOneTwoUpgradeRepresentative073Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 3, -2, 1], ![0, 4, 2, 1], ![1, 2, 4, 1], ![1, 1, -6, 1],
    ![0, 4, -6, 1], ![0, 3, 6, 1], ![0, 0, -8, 1], ![1, 6, 6, 1], ![0, 0, 8, 1],
    ![0, 12, -2, 1], ![1, 5, 8, 1], ![0, 3, -10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative073_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative073Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative073_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative073Code
        oneOneTwoUpgradeRepresentative073Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 073. -/
def oneOneTwoUpgradeRepresentative073 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative073Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative073_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative073Witnesses
  checked := oneOneTwoUpgradeRepresentative073_checked

/-- Escalation code for representative 074. -/
def oneOneTwoUpgradeRepresentative074Code : OneOneTwoUpgradeCode :=
  (8, 8, 13)

/-- Finite witness vectors for representative 074. -/
def oneOneTwoUpgradeRepresentative074Witnesses : Fin 50 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 2, 1], ![0, 3, -4, 1], ![1, 1, 4, 1], ![0, 4, 4, 1],
    ![2, 4, -6, 1], ![0, 2, 6, 1], ![0, 10, -2, 1], ![1, 8, -6, 1], ![0, 9, -6, 1],
    ![0, 7, -8, 1], ![0, 2, -10, 1], ![1, 4, -10, 1], ![0, 7, 8, 1], ![0, 8, 8, 1],
    ![0, 15, 0, 1], ![1, 1, -12, 1], ![0, 4, -12, 1], ![1, 7, 10, 1], ![1, 8, 10, 1],
    ![0, 9, 10, 1], ![0, 3, 12, 1], ![0, 1, -14, 1], ![1, 6, 12, 1], ![0, 11, -12, 1],
    ![0, 19, -4, 1], ![1, 9, 12, 1], ![0, 18, 6, 1], ![1, 3, 14, 1], ![0, 0, -16, 1],
    ![0, 12, 12, 1], ![1, 5, -16, 1], ![0, 18, -10, 1], ![1, 22, -4, 1], ![0, 10, 14, 1],
    ![0, 0, 16, 1], ![1, 10, -16, 1], ![1, 5, 16, 1], ![1, 3, -18, 1], ![0, 5, -18, 1],
    ![4, 12, -16, 1], ![0, 17, -14, 1], ![0, 20, -12, 1], ![3, 22, -10, 1],
    ![0, 1, 18, 1], ![2, 3, 18, 1], ![0, 16, -16, 1], ![0, 3, -20, 1], ![3, 26, -6, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative074_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative074Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative074_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative074Code
        oneOneTwoUpgradeRepresentative074Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 074. -/
def oneOneTwoUpgradeRepresentative074 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative074Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative074_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative074Witnesses
  checked := oneOneTwoUpgradeRepresentative074_checked

/-- Escalation code for representative 075. -/
def oneOneTwoUpgradeRepresentative075Code : OneOneTwoUpgradeCode :=
  (8, 8, 14)

/-- Finite witness vectors for representative 075. -/
def oneOneTwoUpgradeRepresentative075Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 1, 3, 1], ![0, 0, 4, 1], ![1, 7, 1, 1],
    ![1, 5, 4, 1], ![0, 0, 6, 1], ![0, 6, 5, 1], ![0, 1, 7, 1], ![1, 8, 5, 1],
    ![0, 0, -10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative075_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative075Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative075_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative075Code
        oneOneTwoUpgradeRepresentative075Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 075. -/
def oneOneTwoUpgradeRepresentative075 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative075Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative075_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative075Witnesses
  checked := oneOneTwoUpgradeRepresentative075_checked

/-- Escalation code for representative 076. -/
def oneOneTwoUpgradeRepresentative076Code : OneOneTwoUpgradeCode :=
  (8, 8, 15)

/-- Finite witness vectors for representative 076. -/
def oneOneTwoUpgradeRepresentative076Witnesses : Fin 42 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, -4, 1], ![0, 4, -4, 1], ![0, 2, -6, 1], ![0, 3, 4, 1],
    ![2, 7, 2, 1], ![1, 2, -8, 1], ![1, 10, 0, 1], ![0, 10, 2, 1], ![0, 6, 6, 1],
    ![0, 8, -8, 1], ![1, 2, 8, 1], ![0, 6, -10, 1], ![0, 12, 4, 1], ![0, 7, 8, 1],
    ![0, 3, -12, 1], ![0, 2, 10, 1], ![0, 16, 0, 1], ![2, 11, -10, 1], ![0, 17, -2, 1],
    ![1, 9, -12, 1], ![1, 3, -14, 1], ![0, 5, -14, 1], ![0, 4, 12, 1], ![0, 12, -12, 1],
    ![1, 19, 2, 1], ![2, 13, -12, 1], ![0, 0, -16, 1], ![5, 20, -2, 1], ![0, 1, 14, 1],
    ![0, 11, 12, 1], ![2, 15, 10, 1], ![1, 18, 8, 1], ![2, 9, -16, 1], ![1, 10, -16, 1],
    ![0, 1, -18, 1], ![2, 3, -18, 1], ![0, 0, 16, 1], ![0, 19, -12, 1], ![1, 5, 16, 1],
    ![0, 23, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative076_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative076Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative076_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative076Code
        oneOneTwoUpgradeRepresentative076Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 076. -/
def oneOneTwoUpgradeRepresentative076 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative076Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative076_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative076Witnesses
  checked := oneOneTwoUpgradeRepresentative076_checked

/-- Escalation code for representative 077. -/
def oneOneTwoUpgradeRepresentative077Code : OneOneTwoUpgradeCode :=
  (8, 8, 16)

/-- Finite witness vectors for representative 077. -/
def oneOneTwoUpgradeRepresentative077Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 4, -1, 1], ![0, 3, -5, 1], ![0, 3, 3, 1], ![0, 7, 1, 1],
    ![0, 0, 5, 1], ![2, 9, -3, 1], ![0, 7, -7, 1], ![0, 4, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative077_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative077Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative077_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative077Code
        oneOneTwoUpgradeRepresentative077Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 077. -/
def oneOneTwoUpgradeRepresentative077 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative077Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative077_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative077Witnesses
  checked := oneOneTwoUpgradeRepresentative077_checked

/-- Escalation code for representative 078. -/
def oneOneTwoUpgradeRepresentative078Code : OneOneTwoUpgradeCode :=
  (8, 8, 17)

/-- Finite witness vectors for representative 078. -/
def oneOneTwoUpgradeRepresentative078Witnesses : Fin 30 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 3, -4, 1], ![0, 1, -6, 1], ![1, 6, -4, 1], ![0, 6, 2, 1],
    ![0, 4, 4, 1], ![1, 8, 2, 1], ![0, 9, 2, 1], ![0, 7, -8, 1], ![0, 5, 6, 1],
    ![0, 5, -10, 1], ![0, 13, -2, 1], ![0, 11, 4, 1], ![1, 1, -12, 1], ![0, 4, -12, 1],
    ![0, 7, 8, 1], ![0, 8, 8, 1], ![0, 1, 10, 1], ![1, 12, -10, 1], ![1, 16, -6, 1],
    ![2, 4, -14, 1], ![0, 6, -14, 1], ![1, 7, -14, 1], ![1, 8, -14, 1], ![0, 3, 12, 1],
    ![0, 0, -16, 1], ![1, 6, 12, 1], ![1, 5, -16, 1], ![2, 6, -16, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative078_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative078Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative078_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative078Code
        oneOneTwoUpgradeRepresentative078Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 078. -/
def oneOneTwoUpgradeRepresentative078 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative078Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative078_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative078Witnesses
  checked := oneOneTwoUpgradeRepresentative078_checked

/-- Escalation code for representative 079. -/
def oneOneTwoUpgradeRepresentative079Code : OneOneTwoUpgradeCode :=
  (8, 8, 18)

/-- Finite witness vectors for representative 079. -/
def oneOneTwoUpgradeRepresentative079Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 1, 1], ![1, 2, 2, 1], ![0, 2, 3, 1], ![0, 0, 4, 1],
    ![0, 0, 0, 0]]

end Freely290
