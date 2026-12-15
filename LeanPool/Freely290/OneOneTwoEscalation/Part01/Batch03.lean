/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch01
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch02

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

theorem oneOneTwoUpgradeRepresentative079_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative079Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative079_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative079Code
        oneOneTwoUpgradeRepresentative079Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 079. -/
def oneOneTwoUpgradeRepresentative079 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative079Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative079_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative079Witnesses
  checked := oneOneTwoUpgradeRepresentative079_checked

/-- Escalation code for representative 080. -/
def oneOneTwoUpgradeRepresentative080Code : OneOneTwoUpgradeCode :=
  (8, 8, 19)

/-- Finite witness vectors for representative 080. -/
def oneOneTwoUpgradeRepresentative080Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 4, -4, 1], ![0, 2, 2, 1], ![0, 5, -6, 1], ![1, 2, -8, 1],
    ![0, 3, 4, 1], ![2, 8, -6, 1], ![0, 1, -10, 1], ![0, 1, 6, 1], ![2, 3, 6, 1],
    ![1, 9, 4, 1], ![1, 12, -6, 1], ![0, 3, -12, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative080_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative080Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative080_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative080Code
        oneOneTwoUpgradeRepresentative080Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 080. -/
def oneOneTwoUpgradeRepresentative080 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative080Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative080_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative080Witnesses
  checked := oneOneTwoUpgradeRepresentative080_checked

/-- Escalation code for representative 081. -/
def oneOneTwoUpgradeRepresentative081Code : OneOneTwoUpgradeCode :=
  (8, 8, 20)

/-- Finite witness vectors for representative 081. -/
def oneOneTwoUpgradeRepresentative081Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative081_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative081Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative081_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative081Code
        oneOneTwoUpgradeRepresentative081Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 081. -/
def oneOneTwoUpgradeRepresentative081 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative081Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative081_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative081Witnesses
  checked := oneOneTwoUpgradeRepresentative081_checked

/-- Escalation code for representative 082. -/
def oneOneTwoUpgradeRepresentative082Code : OneOneTwoUpgradeCode :=
  (8, 9, 10)

/-- Finite witness vectors for representative 082. -/
def oneOneTwoUpgradeRepresentative082Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 2, 1], ![0, 0, 4, 1], ![0, 6, 0, 1], ![2, 2, 5, 1],
    ![0, 2, 6, 1], ![0, 4, 6, 1], ![0, 8, 4, 1], ![0, 0, 8, 1], ![2, 10, 3, 1],
    ![5, 8, 5, 1], ![0, 6, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative082_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative082Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative082_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative082Code
        oneOneTwoUpgradeRepresentative082Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 082. -/
def oneOneTwoUpgradeRepresentative082 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative082Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative082_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative082Witnesses
  checked := oneOneTwoUpgradeRepresentative082_checked

/-- Escalation code for representative 083. -/
def oneOneTwoUpgradeRepresentative083Code : OneOneTwoUpgradeCode :=
  (8, 9, 11)

/-- Finite witness vectors for representative 083. -/
def oneOneTwoUpgradeRepresentative083Witnesses : Fin 51 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1], ![0, 3, -1, 1], ![1, 3, -3, 1], ![0, 1, -5, 1], ![0, 7, -1, 1],
    ![0, 5, -5, 1], ![1, 1, -7, 1], ![2, 3, -7, 1], ![0, 2, -8, 1], ![0, 2, 8, 1],
    ![0, 4, 8, 1], ![1, 1, 9, 1], ![1, 0, -10, 1], ![1, 5, 9, 1], ![0, 14, 0, 1],
    ![0, 10, -8, 1], ![0, 1, 11, 1], ![1, 8, -10, 1], ![0, 5, 11, 1], ![0, 12, 8, 1],
    ![2, 11, 9, 1], ![2, 9, -11, 1], ![0, 9, 11, 1], ![0, 17, -5, 1], ![2, 0, -14, 1],
    ![0, 19, -1, 1], ![1, 2, 14, 1], ![1, 4, 14, 1], ![0, 13, 11, 1], ![0, -1, 15, 1],
    ![0, 3, 15, 1], ![0, 0, -16, 1], ![2, 20, -6, 1], ![0, 0, 16, 1], ![0, 6, -16, 1],
    ![0, -1, -17, 1], ![0, 3, -17, 1], ![1, 23, -3, 1], ![0, 8, 16, 1], ![0, 7, -17, 1],
    ![1, 2, -18, 1], ![1, 4, -18, 1], ![2, 0, 18, 1], ![3, 25, -1, 1], ![0, 11, -17, 1],
    ![0, 14, -16, 1], ![0, 21, 11, 1], ![0, 14, 16, 1], ![1, 7, -19, 1], ![0, 16, -16, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative083_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative083Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative083_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative083Code
        oneOneTwoUpgradeRepresentative083Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 083. -/
def oneOneTwoUpgradeRepresentative083 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative083Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative083_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative083Witnesses
  checked := oneOneTwoUpgradeRepresentative083_checked

/-- Escalation code for representative 084. -/
def oneOneTwoUpgradeRepresentative084Code : OneOneTwoUpgradeCode :=
  (8, 9, 12)

/-- Finite witness vectors for representative 084. -/
def oneOneTwoUpgradeRepresentative084Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![3, 0, -2, 1], ![0, 2, -4, 1], ![0, 2, 4, 1], ![0, 4, 4, 1],
    ![0, 8, 0, 1], ![3, 0, 6, 1], ![0, 0, -8, 1], ![4, 4, 6, 1], ![0, 0, 8, 1],
    ![0, 6, -8, 1], ![3, 8, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative084_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative084Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative084_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative084Code
        oneOneTwoUpgradeRepresentative084Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 084. -/
def oneOneTwoUpgradeRepresentative084 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative084Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative084_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative084Witnesses
  checked := oneOneTwoUpgradeRepresentative084_checked

/-- Escalation code for representative 085. -/
def oneOneTwoUpgradeRepresentative085Code : OneOneTwoUpgradeCode :=
  (8, 9, 13)

/-- Finite witness vectors for representative 085. -/
def oneOneTwoUpgradeRepresentative085Witnesses : Fin 47 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 0, 2, 1], ![1, 1, 3, 1], ![0, 6, 0, 1], ![0, -1, 5, 1],
    ![0, 1, -7, 1], ![1, 8, 2, 1], ![0, 2, -8, 1], ![0, 4, -8, 1], ![1, 11, -1, 1],
    ![0, 2, 8, 1], ![0, 4, 8, 1], ![0, 1, 9, 1], ![0, -1, -11, 1], ![0, 3, -11, 1],
    ![1, 2, 10, 1], ![1, 4, 10, 1], ![0, 7, -11, 1], ![0, 9, 9, 1], ![1, 1, -13, 1],
    ![0, 12, 8, 1], ![1, 5, -13, 1], ![0, 11, -11, 1], ![2, 7, -13, 1], ![0, 13, 9, 1],
    ![0, 17, -7, 1], ![1, 18, -6, 1], ![1, 8, -14, 1], ![2, 2, 14, 1], ![0, 0, -16, 1],
    ![3, 7, -15, 1], ![1, -1, 15, 1], ![0, 6, -16, 1], ![0, 22, 0, 1], ![0, 8, -16, 1],
    ![0, 0, 16, 1], ![1, 14, -14, 1], ![0, 20, 8, 1], ![0, 6, 16, 1], ![0, 24, 0, 1],
    ![0, 8, 16, 1], ![3, 3, 17, 1], ![0, 21, 9, 1], ![0, 14, -16, 1], ![1, 0, 18, 1],
    ![2, 10, -18, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative085_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative085Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative085_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative085Code
        oneOneTwoUpgradeRepresentative085Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 085. -/
def oneOneTwoUpgradeRepresentative085 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative085Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative085_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative085Witnesses
  checked := oneOneTwoUpgradeRepresentative085_checked

/-- Escalation code for representative 086. -/
def oneOneTwoUpgradeRepresentative086Code : OneOneTwoUpgradeCode :=
  (8, 9, 14)

/-- Finite witness vectors for representative 086. -/
def oneOneTwoUpgradeRepresentative086Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![1, 0, 3, 1], ![0, 0, 4, 1], ![0, 6, 2, 1],
    ![0, 8, 0, 1], ![0, 0, 6, 1], ![1, 8, 3, 1], ![0, 8, 4, 1], ![0, 6, 6, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative086_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative086Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative086_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative086Code
        oneOneTwoUpgradeRepresentative086Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 086. -/
def oneOneTwoUpgradeRepresentative086 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative086Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative086_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative086Witnesses
  checked := oneOneTwoUpgradeRepresentative086_checked

/-- Escalation code for representative 087. -/
def oneOneTwoUpgradeRepresentative087Code : OneOneTwoUpgradeCode :=
  (8, 9, 15)

/-- Finite witness vectors for representative 087. -/
def oneOneTwoUpgradeRepresentative087Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, 1, 1, 1], ![0, -1, 3, 1], ![0, 3, 3, 1], ![1, -1, -7, 1],
    ![0, 8, 0, 1], ![0, 2, -8, 1], ![0, 4, -8, 1], ![1, 4, 6, 1], ![2, 7, 5, 1],
    ![1, 2, -10, 1], ![0, 2, 8, 1], ![0, 4, 8, 1], ![0, 10, -8, 1], ![0, 14, 0, 1],
    ![3, 0, -12, 1], ![0, 12, -8, 1], ![0, -1, -13, 1], ![0, 3, -13, 1], ![2, 6, 10, 1],
    ![0, 17, -1, 1], ![0, 7, -13, 1], ![1, 11, 9, 1], ![3, 2, 12, 1], ![1, 13, -11, 1],
    ![1, 17, 5, 1], ![0, 11, -13, 1], ![0, 0, -16, 1], ![0, 18, -8, 1], ![1, 0, 14, 1],
    ![0, 6, -16, 1], ![0, 1, -17, 1], ![0, 8, -16, 1], ![0, 1, 15, 1], ![1, 8, 14, 1],
    ![0, 5, 15, 1], ![2, 13, -15, 1], ![0, 0, 16, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative087_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative087Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative087_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative087Code
        oneOneTwoUpgradeRepresentative087Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 087. -/
def oneOneTwoUpgradeRepresentative087 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative087Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative087_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative087Witnesses
  checked := oneOneTwoUpgradeRepresentative087_checked

/-- Escalation code for representative 088. -/
def oneOneTwoUpgradeRepresentative088Code : OneOneTwoUpgradeCode :=
  (8, 9, 16)

/-- Finite witness vectors for representative 088. -/
def oneOneTwoUpgradeRepresentative088Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 2, 1, 1], ![0, 4, 1, 1], ![0, 6, -3, 1], ![0, 2, -7, 1],
    ![0, 0, 5, 1], ![3, 6, 3, 1], ![3, 8, -5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative088_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative088Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative088_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative088Code
        oneOneTwoUpgradeRepresentative088Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 088. -/
def oneOneTwoUpgradeRepresentative088 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative088Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative088_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative088Witnesses
  checked := oneOneTwoUpgradeRepresentative088_checked

/-- Escalation code for representative 089. -/
def oneOneTwoUpgradeRepresentative089Code : OneOneTwoUpgradeCode :=
  (8, 9, 17)

/-- Finite witness vectors for representative 089. -/
def oneOneTwoUpgradeRepresentative089Witnesses : Fin 27 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -1, -5, 1], ![0, 5, -3, 1], ![0, -1, -7, 1], ![0, 3, -7, 1],
    ![0, 2, -8, 1], ![0, 4, -8, 1], ![0, 7, -7, 1], ![2, 2, 6, 1], ![1, 10, 2, 1],
    ![1, 11, -5, 1], ![3, -1, -11, 1], ![0, 2, 8, 1], ![0, 4, 8, 1], ![0, -1, 9, 1],
    ![0, 3, 9, 1], ![1, 14, -6, 1], ![1, 0, 10, 1], ![0, 7, 9, 1], ![0, 10, 8, 1],
    ![0, 17, -3, 1], ![1, 3, 11, 1], ![0, 12, 8, 1], ![0, 11, 9, 1], ![1, 7, 11, 1],
    ![0, 0, -16, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative089_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative089Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative089_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative089Code
        oneOneTwoUpgradeRepresentative089Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 089. -/
def oneOneTwoUpgradeRepresentative089 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative089Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative089_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative089Witnesses
  checked := oneOneTwoUpgradeRepresentative089_checked

/-- Escalation code for representative 090. -/
def oneOneTwoUpgradeRepresentative090Code : OneOneTwoUpgradeCode :=
  (8, 9, 18)

/-- Finite witness vectors for representative 090. -/
def oneOneTwoUpgradeRepresentative090Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 4, -2, 1], ![0, 2, 2, 1], ![0, 4, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative090_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative090Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative090_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative090Code
        oneOneTwoUpgradeRepresentative090Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 090. -/
def oneOneTwoUpgradeRepresentative090 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative090Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative090_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative090Witnesses
  checked := oneOneTwoUpgradeRepresentative090_checked

/-- Escalation code for representative 091. -/
def oneOneTwoUpgradeRepresentative091Code : OneOneTwoUpgradeCode :=
  (8, 9, 19)

/-- Finite witness vectors for representative 091. -/
def oneOneTwoUpgradeRepresentative091Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, 1, 1], ![2, 0, 2, 1], ![0, 1, 3, 1], ![0, 2, -8, 1],
    ![0, -1, -9, 1], ![0, 3, -9, 1], ![1, 0, -10, 1], ![1, 0, 6, 1], ![0, 7, -9, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative091_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative091Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative091_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative091Code
        oneOneTwoUpgradeRepresentative091Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 091. -/
def oneOneTwoUpgradeRepresentative091 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative091Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative091_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative091Witnesses
  checked := oneOneTwoUpgradeRepresentative091_checked

/-- Escalation code for representative 092. -/
def oneOneTwoUpgradeRepresentative092Code : OneOneTwoUpgradeCode :=
  (8, 9, 20)

/-- Finite witness vectors for representative 092. -/
def oneOneTwoUpgradeRepresentative092Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative092_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative092Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative092_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative092Code
        oneOneTwoUpgradeRepresentative092Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 092. -/
def oneOneTwoUpgradeRepresentative092 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative092Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative092_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative092Witnesses
  checked := oneOneTwoUpgradeRepresentative092_checked

/-- Escalation code for representative 093. -/
def oneOneTwoUpgradeRepresentative093Code : OneOneTwoUpgradeCode :=
  (8, 10, 10)

/-- Finite witness vectors for representative 093. -/
def oneOneTwoUpgradeRepresentative093Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, -1, 1, 1], ![0, -1, 3, 1], ![0, 0, 4, 1], ![0, -1, 5, 1], ![1, 6, 2, 1],
    ![1, 4, 5, 1], ![0, -1, 7, 1], ![0, 5, 6, 1], ![0, 0, 8, 1], ![1, 7, 6, 1],
    ![0, -1, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative093_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative093Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative093_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative093Code
        oneOneTwoUpgradeRepresentative093Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 093. -/
def oneOneTwoUpgradeRepresentative093 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative093Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative093_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative093Witnesses
  checked := oneOneTwoUpgradeRepresentative093_checked

/-- Escalation code for representative 094. -/
def oneOneTwoUpgradeRepresentative094Code : OneOneTwoUpgradeCode :=
  (8, 10, 11)

/-- Finite witness vectors for representative 094. -/
def oneOneTwoUpgradeRepresentative094Witnesses : Fin 46 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, -2, 1], ![0, 1, -4, 1], ![1, 2, 4, 1], ![0, -1, -6, 1],
    ![0, 7, 2, 1], ![0, 3, 6, 1], ![2, 4, 6, 1], ![3, 8, -4, 1], ![0, 9, 4, 1],
    ![0, 5, -8, 1], ![0, 5, 8, 1], ![1, 0, -10, 1], ![0, -1, 10, 1], ![0, 8, 8, 1],
    ![1, 4, 10, 1], ![2, 5, 10, 1], ![1, 15, 0, 1], ![1, 2, -12, 1], ![0, 1, 12, 1],
    ![0, 10, -10, 1], ![0, 15, -6, 1], ![1, 17, 2, 1], ![0, 17, -4, 1], ![0, 9, -12, 1],
    ![1, 13, -10, 1], ![0, 2, 14, 1], ![0, 6, -14, 1], ![0, 7, -14, 1], ![4, 18, -6, 1],
    ![0, 12, 12, 1], ![0, 0, -16, 1], ![1, 21, -2, 1], ![0, 0, 16, 1], ![2, 2, 16, 1],
    ![0, 11, 14, 1], ![2, 15, 12, 1], ![2, 12, 14, 1], ![0, 19, -10, 1], ![0, 21, -8, 1],
    ![0, 2, -18, 1], ![1, 18, -12, 1], ![1, 1, 18, 1], ![1, 22, 8, 1], ![0, 13, -16, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative094_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative094Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative094_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative094Code
        oneOneTwoUpgradeRepresentative094Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 094. -/
def oneOneTwoUpgradeRepresentative094 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative094Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative094_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative094Witnesses
  checked := oneOneTwoUpgradeRepresentative094_checked

/-- Escalation code for representative 095. -/
def oneOneTwoUpgradeRepresentative095Code : OneOneTwoUpgradeCode :=
  (8, 10, 12)

/-- Finite witness vectors for representative 095. -/
def oneOneTwoUpgradeRepresentative095Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 2, 1], ![0, 4, -2, 1], ![2, 3, -4, 1], ![0, 1, -6, 1],
    ![0, 5, 4, 1], ![1, 2, 6, 1], ![0, 0, -8, 1], ![0, 8, 4, 1], ![0, 0, 8, 1],
    ![1, 11, -2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative095_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative095Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative095_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative095Code
        oneOneTwoUpgradeRepresentative095Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 095. -/
def oneOneTwoUpgradeRepresentative095 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative095Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative095_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative095Witnesses
  checked := oneOneTwoUpgradeRepresentative095_checked

/-- Escalation code for representative 096. -/
def oneOneTwoUpgradeRepresentative096Code : OneOneTwoUpgradeCode :=
  (8, 10, 13)

/-- Finite witness vectors for representative 096. -/
def oneOneTwoUpgradeRepresentative096Witnesses : Fin 42 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![1, 0, 2, 1], ![0, 3, 2, 1], ![0, 1, 4, 1], ![0, 2, -6, 1],
    ![2, 6, -4, 1], ![1, 1, 6, 1], ![1, 9, -2, 1], ![0, 9, -4, 1], ![0, 5, -8, 1],
    ![0, 7, 6, 1], ![1, 1, -10, 1], ![0, 5, 8, 1], ![0, 11, -6, 1], ![0, 6, -10, 1],
    ![0, 2, 10, 1], ![0, 1, -12, 1], ![0, 15, -2, 1], ![2, 10, 8, 1], ![0, 16, 0, 1],
    ![1, 8, 10, 1], ![1, 2, 12, 1], ![0, 4, 12, 1], ![0, 3, -14, 1], ![0, 11, 10, 1],
    ![1, 18, -4, 1], ![2, 12, 10, 1], ![0, -1, 14, 1], ![5, 19, 0, 1], ![0, 0, -16, 1],
    ![0, 10, -14, 1], ![2, 14, -12, 1], ![1, 17, -10, 1], ![2, 8, 14, 1], ![1, 9, 14, 1],
    ![0, 0, 16, 1], ![2, 2, 16, 1], ![0, -1, -18, 1], ![0, 18, 10, 1], ![1, 4, -18, 1],
    ![0, 22, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative096_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative096Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative096_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative096Code
        oneOneTwoUpgradeRepresentative096Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 096. -/
def oneOneTwoUpgradeRepresentative096 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative096Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative096_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative096Witnesses
  checked := oneOneTwoUpgradeRepresentative096_checked

/-- Escalation code for representative 097. -/
def oneOneTwoUpgradeRepresentative097Code : OneOneTwoUpgradeCode :=
  (8, 10, 14)

/-- Finite witness vectors for representative 097. -/
def oneOneTwoUpgradeRepresentative097Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![1, 0, 3, 1], ![0, 0, 4, 1], ![2, 2, 4, 1],
    ![0, 2, 5, 1], ![0, 0, 6, 1], ![1, 5, 5, 1], ![0, 10, -1, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative097_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative097Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative097_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative097Code
        oneOneTwoUpgradeRepresentative097Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 097. -/
def oneOneTwoUpgradeRepresentative097 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative097Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative097_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative097Witnesses
  checked := oneOneTwoUpgradeRepresentative097_checked

/-- Escalation code for representative 098. -/
def oneOneTwoUpgradeRepresentative098Code : OneOneTwoUpgradeCode :=
  (8, 10, 15)

/-- Finite witness vectors for representative 098. -/
def oneOneTwoUpgradeRepresentative098Witnesses : Fin 34 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, 2, 1], ![1, 3, -4, 1], ![1, 1, -6, 1], ![1, 2, 4, 1],
    ![0, 4, 4, 1], ![0, 6, -6, 1], ![0, 2, 6, 1], ![0, 5, -8, 1], ![1, 5, 6, 1],
    ![0, 2, -10, 1], ![0, 8, -8, 1], ![0, 12, -4, 1], ![0, 5, 8, 1], ![1, 6, 8, 1],
    ![1, 2, -12, 1], ![0, 4, -12, 1], ![1, 15, 0, 1], ![0, 15, 2, 1], ![0, 6, 10, 1],
    ![0, -1, -14, 1], ![0, 9, -12, 1], ![0, 1, 12, 1], ![1, 3, 12, 1], ![1, 11, -12, 1],
    ![3, 5, 12, 1], ![0, 19, -2, 1], ![0, 0, -16, 1], ![2, 2, -16, 1], ![1, 0, 14, 1],
    ![0, 3, 14, 1], ![2, 4, 14, 1], ![0, 20, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative098_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative098Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative098_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative098Code
        oneOneTwoUpgradeRepresentative098Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 098. -/
def oneOneTwoUpgradeRepresentative098 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative098Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative098_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative098Witnesses
  checked := oneOneTwoUpgradeRepresentative098_checked

/-- Escalation code for representative 099. -/
def oneOneTwoUpgradeRepresentative099Code : OneOneTwoUpgradeCode :=
  (8, 10, 16)

/-- Finite witness vectors for representative 099. -/
def oneOneTwoUpgradeRepresentative099Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![1, 3, -1, 1], ![1, 2, -5, 1], ![0, 4, -5, 1], ![0, 4, 3, 1],
    ![0, 0, 5, 1], ![0, 5, -7, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative099_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative099Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative099_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative099Code
        oneOneTwoUpgradeRepresentative099Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 099. -/
def oneOneTwoUpgradeRepresentative099 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative099Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative099_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative099Witnesses
  checked := oneOneTwoUpgradeRepresentative099_checked

/-- Escalation code for representative 100. -/
def oneOneTwoUpgradeRepresentative100Code : OneOneTwoUpgradeCode :=
  (8, 10, 17)

/-- Finite witness vectors for representative 100. -/
def oneOneTwoUpgradeRepresentative100Witnesses : Fin 22 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 2, -4, 1], ![0, 2, 2, 1], ![0, 3, -6, 1], ![0, 1, 4, 1],
    ![1, 3, 4, 1], ![2, 3, -8, 1], ![0, -1, 6, 1], ![0, -1, -10, 1], ![1, 4, 6, 1],
    ![0, 8, -8, 1], ![0, 11, 2, 1], ![1, 10, 4, 1], ![0, 1, -12, 1], ![0, 5, 8, 1],
    ![0, 12, 4, 1], ![1, 7, 8, 1], ![0, 8, 8, 1], ![0, 3, 10, 1], ![0, 2, -14, 1],
    ![2, 10, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative100_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative100Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative100_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative100Code
        oneOneTwoUpgradeRepresentative100Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 100. -/
def oneOneTwoUpgradeRepresentative100 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative100Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative100_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative100Witnesses
  checked := oneOneTwoUpgradeRepresentative100_checked

/-- Escalation code for representative 101. -/
def oneOneTwoUpgradeRepresentative101Code : OneOneTwoUpgradeCode :=
  (8, 10, 18)

/-- Finite witness vectors for representative 101. -/
def oneOneTwoUpgradeRepresentative101Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, 1, 1], ![0, 5, -2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative101_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative101Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative101_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative101Code
        oneOneTwoUpgradeRepresentative101Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 101. -/
def oneOneTwoUpgradeRepresentative101 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative101Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative101_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative101Witnesses
  checked := oneOneTwoUpgradeRepresentative101_checked

/-- Escalation code for representative 102. -/
def oneOneTwoUpgradeRepresentative102Code : OneOneTwoUpgradeCode :=
  (8, 10, 19)

/-- Finite witness vectors for representative 102. -/
def oneOneTwoUpgradeRepresentative102Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, -6, 1], ![1, 1, 2, 1], ![1, 4, -6, 1], ![2, 5, -6, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative102_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative102Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative102_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative102Code
        oneOneTwoUpgradeRepresentative102Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 102. -/
def oneOneTwoUpgradeRepresentative102 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative102Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative102_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative102Witnesses
  checked := oneOneTwoUpgradeRepresentative102_checked

/-- Escalation code for representative 103. -/
def oneOneTwoUpgradeRepresentative103Code : OneOneTwoUpgradeCode :=
  (8, 11, 10)

/-- Finite witness vectors for representative 103. -/
def oneOneTwoUpgradeRepresentative103Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -2, 3, 1], ![0, 0, 4, 1], ![1, -2, 5, 1], ![0, 4, 4, 1],
    ![1, 6, 3, 1], ![0, 8, 0, 1], ![1, 2, 7, 1], ![0, 0, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative103_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative103Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative103_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative103Code
        oneOneTwoUpgradeRepresentative103Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 103. -/
def oneOneTwoUpgradeRepresentative103 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative103Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative103_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative103Witnesses
  checked := oneOneTwoUpgradeRepresentative103_checked

/-- Escalation code for representative 104. -/
def oneOneTwoUpgradeRepresentative104Code : OneOneTwoUpgradeCode :=
  (8, 11, 11)

/-- Finite witness vectors for representative 104. -/
def oneOneTwoUpgradeRepresentative104Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  ![![0, -1, 1, 1], ![2, 0, 2, 1], ![0, -2, 4, 1], ![0, 2, 4, 1], ![1, -2, -6, 1],
    ![0, 7, 1, 1], ![0, 1, -7, 1], ![0, 3, -7, 1], ![1, 3, 7, 1], ![2, 6, 6, 1],
    ![1, 1, -9, 1], ![0, 1, 9, 1], ![0, 3, 9, 1], ![0, 9, -7, 1], ![0, 13, 1, 1],
    ![3, -1, -11, 1], ![0, 11, -7, 1], ![0, -2, -12, 1], ![0, 2, -12, 1], ![2, 5, 11, 1],
    ![0, 16, 0, 1], ![0, 6, -12, 1], ![1, 10, 10, 1], ![3, 1, 13, 1], ![1, 12, -10, 1],
    ![1, 16, 6, 1], ![0, 10, -12, 1], ![0, -1, -15, 1], ![0, 17, -7, 1], ![1, -1, 15, 1],
    ![0, 5, -15, 1], ![0, 0, -16, 1], ![0, 7, -15, 1], ![0, 0, 16, 1], ![1, 7, 15, 1],
    ![0, 4, 16, 1], ![2, 12, -14, 1], ![0, -1, 17, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative104_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative104Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative104_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative104Code
        oneOneTwoUpgradeRepresentative104Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 104. -/
def oneOneTwoUpgradeRepresentative104 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative104Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative104_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative104Witnesses
  checked := oneOneTwoUpgradeRepresentative104_checked

/-- Escalation code for representative 105. -/
def oneOneTwoUpgradeRepresentative105Code : OneOneTwoUpgradeCode :=
  (8, 11, 12)

/-- Finite witness vectors for representative 105. -/
def oneOneTwoUpgradeRepresentative105Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, -2, -2, 1], ![0, 2, -2, 1], ![0, 4, 0, 1], ![3, -2, 4, 1], ![0, 6, -2, 1],
    ![0, -2, 6, 1], ![0, 2, 6, 1], ![0, 0, -8, 1], ![3, 4, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative105_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative105Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative105_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative105Code
        oneOneTwoUpgradeRepresentative105Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 105. -/
def oneOneTwoUpgradeRepresentative105 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative105Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative105_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative105Witnesses
  checked := oneOneTwoUpgradeRepresentative105_checked

/-- Escalation code for representative 106. -/
def oneOneTwoUpgradeRepresentative106Code : OneOneTwoUpgradeCode :=
  (8, 11, 13)

/-- Finite witness vectors for representative 106. -/
def oneOneTwoUpgradeRepresentative106Witnesses : Fin 35 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -4, 1], ![0, -1, -5, 1], ![0, 3, 3, 1], ![1, -1, 5, 1],
    ![0, 5, -5, 1], ![0, 8, 0, 1], ![0, 7, -5, 1], ![1, 9, -3, 1], ![0, 9, 3, 1],
    ![0, 10, -4, 1], ![1, 11, -3, 1], ![0, 11, 3, 1], ![1, -1, -11, 1], ![3, 6, 8, 1],
    ![2, 5, 9, 1], ![0, 13, -5, 1], ![0, -1, 11, 1], ![1, 7, -11, 1], ![0, 1, -13, 1],
    ![0, -2, 12, 1], ![0, 2, 12, 1], ![0, 7, 11, 1], ![1, 17, -3, 1], ![0, 6, 12, 1],
    ![1, 3, 13, 1], ![0, 9, -13, 1], ![1, -2, 14, 1], ![1, 2, 14, 1], ![0, 0, -16, 1],
    ![0, 20, 0, 1], ![0, 4, -16, 1], ![3, 1, 15, 1], ![2, 9, -15, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative106_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative106Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative106_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative106Code
        oneOneTwoUpgradeRepresentative106Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 106. -/
def oneOneTwoUpgradeRepresentative106 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative106Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative106_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative106Witnesses
  checked := oneOneTwoUpgradeRepresentative106_checked

/-- Escalation code for representative 107. -/
def oneOneTwoUpgradeRepresentative107Code : OneOneTwoUpgradeCode :=
  (8, 11, 14)

/-- Finite witness vectors for representative 107. -/
def oneOneTwoUpgradeRepresentative107Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 4, 0, 1], ![0, 0, 4, 1], ![1, 4, 3, 1],
    ![0, 4, 4, 1], ![0, 0, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative107_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative107Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative107_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative107Code
        oneOneTwoUpgradeRepresentative107Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 107. -/
def oneOneTwoUpgradeRepresentative107 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative107Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative107_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative107Witnesses
  checked := oneOneTwoUpgradeRepresentative107_checked

/-- Escalation code for representative 108. -/
def oneOneTwoUpgradeRepresentative108Code : OneOneTwoUpgradeCode :=
  (8, 11, 15)

/-- Finite witness vectors for representative 108. -/
def oneOneTwoUpgradeRepresentative108Witnesses : Fin 27 → (Fin 4 → ℤ) :=
  ![![0, -1, -3, 1], ![1, -2, 2, 1], ![0, 4, 0, 1], ![0, -2, 4, 1], ![0, 2, 4, 1],
    ![0, 1, 5, 1], ![0, 3, 5, 1], ![0, 6, 4, 1], ![2, 1, -9, 1], ![1, 9, -5, 1],
    ![1, 10, 2, 1], ![3, -2, 8, 1], ![0, 1, -11, 1], ![0, 3, -11, 1], ![0, -2, -12, 1],
    ![0, 2, -12, 1], ![1, 13, 3, 1], ![1, -1, -13, 1], ![0, 6, -12, 1], ![0, 9, -11, 1],
    ![0, 16, 0, 1], ![1, 2, -14, 1], ![0, 11, -11, 1], ![0, 10, -12, 1], ![1, 6, -14, 1],
    ![0, -1, 13, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative108_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative108Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative108_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative108Code
        oneOneTwoUpgradeRepresentative108Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 108. -/
def oneOneTwoUpgradeRepresentative108 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative108Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative108_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative108Witnesses
  checked := oneOneTwoUpgradeRepresentative108_checked

/-- Escalation code for representative 109. -/
def oneOneTwoUpgradeRepresentative109Code : OneOneTwoUpgradeCode :=
  (8, 11, 16)

/-- Finite witness vectors for representative 109. -/
def oneOneTwoUpgradeRepresentative109Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, -2, -5, 1], ![0, -2, 3, 1], ![0, 2, 3, 1], ![3, -2, -7, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative109_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative109Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative109_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative109Code
        oneOneTwoUpgradeRepresentative109Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 109. -/
def oneOneTwoUpgradeRepresentative109 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative109Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative109_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative109Witnesses
  checked := oneOneTwoUpgradeRepresentative109_checked

/-- Escalation code for representative 110. -/
def oneOneTwoUpgradeRepresentative110Code : OneOneTwoUpgradeCode :=
  (8, 11, 17)

/-- Finite witness vectors for representative 110. -/
def oneOneTwoUpgradeRepresentative110Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![0, -2, -4, 1], ![0, 2, -4, 1], ![0, 4, 0, 1], ![1, -1, -7, 1], ![0, 6, -4, 1],
    ![2, 7, -3, 1], ![0, -1, -9, 1], ![0, 9, -1, 1], ![1, -2, -10, 1], ![0, -1, 7, 1],
    ![0, 11, -1, 1], ![0, 7, -9, 1], ![0, 5, 7, 1], ![2, 9, 5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative110_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative110Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative110_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative110Code
        oneOneTwoUpgradeRepresentative110Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 110. -/
def oneOneTwoUpgradeRepresentative110 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative110Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative110_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative110Witnesses
  checked := oneOneTwoUpgradeRepresentative110_checked

/-- Escalation code for representative 111. -/
def oneOneTwoUpgradeRepresentative111Code : OneOneTwoUpgradeCode :=
  (8, 11, 18)

/-- Finite witness vectors for representative 111. -/
def oneOneTwoUpgradeRepresentative111Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative111_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative111Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative111_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative111Code
        oneOneTwoUpgradeRepresentative111Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 111. -/
def oneOneTwoUpgradeRepresentative111 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative111Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative111_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative111Witnesses
  checked := oneOneTwoUpgradeRepresentative111_checked

/-- Escalation code for representative 112. -/
def oneOneTwoUpgradeRepresentative112Code : OneOneTwoUpgradeCode :=
  (8, 12, 10)

/-- Finite witness vectors for representative 112. -/
def oneOneTwoUpgradeRepresentative112Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 1, 1], ![0, 0, 4, 1], ![1, -1, 5, 1], ![0, 2, 5, 1],
    ![1, 1, 6, 1], ![0, 3, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative112_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative112Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative112_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative112Code
        oneOneTwoUpgradeRepresentative112Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 112. -/
def oneOneTwoUpgradeRepresentative112 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative112Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative112_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative112Witnesses
  checked := oneOneTwoUpgradeRepresentative112_checked

/-- Escalation code for representative 113. -/
def oneOneTwoUpgradeRepresentative113Code : OneOneTwoUpgradeCode :=
  (8, 12, 11)

/-- Finite witness vectors for representative 113. -/
def oneOneTwoUpgradeRepresentative113Witnesses : Fin 30 → (Fin 4 → ℤ) :=
  ![![0, -2, -2, 1], ![0, 1, 2, 1], ![0, -1, 4, 1], ![1, 4, 2, 1], ![0, 4, -4, 1],
    ![0, 2, -6, 1], ![1, 6, -4, 1], ![0, 7, -4, 1], ![0, 5, 6, 1], ![0, 3, -8, 1],
    ![0, 3, 8, 1], ![0, 11, 0, 1], ![0, 9, -6, 1], ![1, -1, 10, 1], ![0, 2, 10, 1],
    ![0, 5, -10, 1], ![0, 6, -10, 1], ![0, -1, -12, 1], ![1, 10, 8, 1], ![1, 14, 4, 1],
    ![2, 2, 12, 1], ![0, 4, 12, 1], ![1, 5, 12, 1], ![1, 6, 12, 1], ![0, 1, -14, 1],
    ![0, -2, 14, 1], ![1, 4, -14, 1], ![1, 3, 14, 1], ![2, 4, 14, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative113_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative113Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative113_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative113Code
        oneOneTwoUpgradeRepresentative113Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 113. -/
def oneOneTwoUpgradeRepresentative113 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative113Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative113_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative113Witnesses
  checked := oneOneTwoUpgradeRepresentative113_checked

/-- Escalation code for representative 114. -/
def oneOneTwoUpgradeRepresentative114Code : OneOneTwoUpgradeCode :=
  (8, 12, 12)

/-- Finite witness vectors for representative 114. -/
def oneOneTwoUpgradeRepresentative114Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![1, 2, 0, 1], ![1, 1, -4, 1], ![0, 3, -4, 1], ![0, 3, 4, 1],
    ![0, -1, 6, 1], ![0, 4, -6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative114_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative114Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative114_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative114Code
        oneOneTwoUpgradeRepresentative114Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 114. -/
def oneOneTwoUpgradeRepresentative114 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative114Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative114_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative114Witnesses
  checked := oneOneTwoUpgradeRepresentative114_checked

/-- Escalation code for representative 115. -/
def oneOneTwoUpgradeRepresentative115Code : OneOneTwoUpgradeCode :=
  (8, 12, 13)

/-- Finite witness vectors for representative 115. -/
def oneOneTwoUpgradeRepresentative115Witnesses : Fin 26 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, -4, 1], ![2, 1, -4, 1], ![0, -2, -6, 1], ![0, 5, 2, 1],
    ![0, 4, 4, 1], ![0, 1, 6, 1], ![1, 1, -8, 1], ![0, 3, -8, 1], ![2, 7, -6, 1],
    ![1, 1, 8, 1], ![0, 1, -10, 1], ![1, 11, 2, 1], ![0, 8, -8, 1], ![0, -2, 10, 1],
    ![0, 10, 6, 1], ![0, 8, 8, 1], ![2, 2, -12, 1], ![0, 4, -12, 1], ![1, 5, -12, 1],
    ![0, -1, 12, 1], ![0, 7, -12, 1], ![1, 0, -14, 1], ![3, 1, -14, 1], ![2, 9, -12, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative115_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative115Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative115_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative115Code
        oneOneTwoUpgradeRepresentative115Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 115. -/
def oneOneTwoUpgradeRepresentative115 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative115Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative115_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative115Witnesses
  checked := oneOneTwoUpgradeRepresentative115_checked

/-- Escalation code for representative 116. -/
def oneOneTwoUpgradeRepresentative116Code : OneOneTwoUpgradeCode :=
  (8, 12, 14)

/-- Finite witness vectors for representative 116. -/
def oneOneTwoUpgradeRepresentative116Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, -2, 1, 1], ![0, 0, 2, 1], ![1, 0, 3, 1], ![0, 0, 4, 1], ![0, -2, 5, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative116_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative116Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative116_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative116Code
        oneOneTwoUpgradeRepresentative116Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 116. -/
def oneOneTwoUpgradeRepresentative116 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative116Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative116_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative116Witnesses
  checked := oneOneTwoUpgradeRepresentative116_checked

/-- Escalation code for representative 117. -/
def oneOneTwoUpgradeRepresentative117Code : OneOneTwoUpgradeCode :=
  (8, 12, 15)

/-- Finite witness vectors for representative 117. -/
def oneOneTwoUpgradeRepresentative117Witnesses : Fin 18 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -1, 2, 1], ![0, 2, 2, 1], ![0, -1, 4, 1], ![0, 6, -2, 1],
    ![1, 4, -6, 1], ![0, -2, 6, 1], ![0, 3, -8, 1], ![1, 3, 6, 1], ![0, -2, -10, 1],
    ![2, 6, -8, 1], ![0, 11, 0, 1], ![0, 3, 8, 1], ![1, 8, 6, 1], ![0, -1, -12, 1],
    ![1, 10, -8, 1], ![0, 1, 10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative117_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative117Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative117_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative117Code
        oneOneTwoUpgradeRepresentative117Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 117. -/
def oneOneTwoUpgradeRepresentative117 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative117Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative117_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative117Witnesses
  checked := oneOneTwoUpgradeRepresentative117_checked

/-- Escalation code for representative 118. -/
def oneOneTwoUpgradeRepresentative118Code : OneOneTwoUpgradeCode :=
  (8, 12, 16)

/-- Finite witness vectors for representative 118. -/
def oneOneTwoUpgradeRepresentative118Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, -1, -5, 1], ![0, -1, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative118_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative118Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative118_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative118Code
        oneOneTwoUpgradeRepresentative118Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 118. -/
def oneOneTwoUpgradeRepresentative118 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative118Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative118_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative118Witnesses
  checked := oneOneTwoUpgradeRepresentative118_checked

/-- Escalation code for representative 119. -/
def oneOneTwoUpgradeRepresentative119Code : OneOneTwoUpgradeCode :=
  (8, 12, 17)

/-- Finite witness vectors for representative 119. -/
def oneOneTwoUpgradeRepresentative119Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, -1, -4, 1], ![0, -2, 2, 1], ![1, 0, -6, 1], ![1, 3, 2, 1], ![2, 4, 2, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative119_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative119Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative119_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative119Code
        oneOneTwoUpgradeRepresentative119Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 119. -/
def oneOneTwoUpgradeRepresentative119 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative119Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative119_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative119Witnesses
  checked := oneOneTwoUpgradeRepresentative119_checked

/-- Escalation code for representative 120. -/
def oneOneTwoUpgradeRepresentative120Code : OneOneTwoUpgradeCode :=
  (8, 13, 10)

/-- Finite witness vectors for representative 120. -/
def oneOneTwoUpgradeRepresentative120Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, -2, 2, 1], ![0, 2, 0, 1], ![0, 0, 4, 1], ![0, 2, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative120_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative120Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative120_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative120Code
        oneOneTwoUpgradeRepresentative120Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 120. -/
def oneOneTwoUpgradeRepresentative120 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative120Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative120_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative120Witnesses
  checked := oneOneTwoUpgradeRepresentative120_checked

/-- Escalation code for representative 121. -/
def oneOneTwoUpgradeRepresentative121Code : OneOneTwoUpgradeCode :=
  (8, 13, 11)

/-- Finite witness vectors for representative 121. -/
def oneOneTwoUpgradeRepresentative121Witnesses : Fin 19 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, 3, 1], ![1, 3, 1, 1], ![0, 3, 3, 1], ![1, 1, 5, 1],
    ![1, 0, 6, 1], ![0, -3, 7, 1], ![0, -2, -8, 1], ![0, -2, 8, 1], ![0, -3, -9, 1],
    ![0, 1, -9, 1], ![0, 4, 8, 1], ![0, 6, -8, 1], ![0, 5, -9, 1], ![1, -3, -11, 1],
    ![0, 9, 7, 1], ![2, 4, 10, 1], ![3, 1, 11, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative121_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative121Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative121_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative121Code
        oneOneTwoUpgradeRepresentative121Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 121. -/
def oneOneTwoUpgradeRepresentative121 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative121Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative121_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative121Witnesses
  checked := oneOneTwoUpgradeRepresentative121_checked

/-- Escalation code for representative 122. -/
def oneOneTwoUpgradeRepresentative122Code : OneOneTwoUpgradeCode :=
  (8, 13, 12)

end Freely290
