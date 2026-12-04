/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeEscalation.Batch01
public import LeanPool.Freely290.OneOneThreeEscalation.Batch02

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.OneOneThreeTail

/-! # Positive truant-six extensions of the 113 seed with one possible missing test

The positive coefficient box has 829 raw codes and 89 signed representatives.
Every representative has a diagonal 113 tail with fourth coefficient not
divisible by nine. The finite initial witnesses cover all squarefree values
except possibly 15. An ambient form containing any such extension is therefore
universal as soon as the ambient form itself represents 15.
-/


@[expose] public section

namespace Freely290

theorem oneOneThreeUpgradeRepresentative048_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative048Code)
        ![0, -1, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative048_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative048Code) :=
  oneOneThreeUpgradeRepresentative048.universal_of_fifteen
    ⟨![0, -1, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative048Code)
            ![0, -1, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative048_fifteen_checked⟩

/-- Escalation code for representative 049. -/
def oneOneThreeUpgradeRepresentative049Code : OneOneThreeUpgradeCode :=
  (5, 6, 10)

/-- Finite witness vectors for representative 049. -/
def oneOneThreeUpgradeRepresentative049Witnesses : Fin 71 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1], ![0, 0, 0, 0], ![1, 0, 2, 1], ![1, 4, -1, 1], ![0, 1, 3, 1],
    ![0, 4, -3, 1], ![2, 2, -4, 1], ![0, 7, 0, 1], ![7, 0, 2, 1], ![0, 6, 3, 1],
    ![1, 1, 5, 1], ![0, 1, -6, 1], ![3, 0, -6, 1], ![1, 9, 2, 1], ![2, 0, 6, 1],
    ![0, 3, 6, 1], ![0, 4, 6, 1], ![0, 10, 3, 1], ![1, -1, 7, 1], ![1, 2, 7, 1],
    ![3, 5, -7, 1], ![0, 12, -3, 1], ![1, 5, 7, 1], ![0, -1, 8, 1], ![0, 2, 8, 1],
    ![0, 0, -9, 1], ![1, 4, 8, 1], ![0, 5, 8, 1], ![3, 3, -9, 1], ![0, 0, 9, 1],
    ![2, 1, 9, 1], ![0, -1, -10, 1], ![0, 2, -10, 1], ![1, 3, -10, 1], ![1, 4, -10, 1],
    ![0, 5, -10, 1], ![0, 7, 9, 1], ![1, 17, -2, 1], ![1, -1, -11, 1], ![0, 11, 8, 1],
    ![0, 8, -10, 1], ![2, 17, -4, 1], ![1, 5, -11, 1], ![1, 0, 11, 1], ![3, -1, 11, 1],
    ![1, 13, 8, 1], ![2, 0, -12, 1], ![0, 3, -12, 1], ![0, 4, -12, 1], ![0, 20, -1, 1],
    ![1, 7, 11, 1], ![0, 1, 12, 1], ![3, 0, 12, 1], ![1, 13, -10, 1], ![1, 1, -13, 1],
    ![0, 19, -6, 1], ![0, 6, 12, 1], ![0, 16, -9, 1], ![2, 5, -13, 1], ![0, 17, 8, 1],
    ![3, 10, -12, 1], ![0, 16, 9, 1], ![5, 10, -12, 1], ![1, 14, -11, 1], ![0, 10, 12, 1],
    ![0, 18, -9, 1], ![9, 6, 12, 1], ![0, 13, -12, 1], ![11, -1, -13, 1], ![0, 18, 9, 1],
    ![2, 2, 14, 1]]

theorem oneOneThreeUpgradeRepresentative049_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative049Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative049_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative049Code
        oneOneThreeUpgradeRepresentative049Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 049. -/
def oneOneThreeUpgradeRepresentative049 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative049Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative049_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative049Witnesses
  checked := oneOneThreeUpgradeRepresentative049_checked

theorem oneOneThreeUpgradeRepresentative049_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative049Code)
        ![0, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative049_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative049Code) :=
  oneOneThreeUpgradeRepresentative049.universal_of_fifteen
    ⟨![0, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative049Code)
            ![0, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative049_fifteen_checked⟩

/-- Escalation code for representative 050. -/
def oneOneThreeUpgradeRepresentative050Code : OneOneThreeUpgradeCode :=
  (5, 6, 11)

/-- Finite witness vectors for representative 050. -/
def oneOneThreeUpgradeRepresentative050Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![2, 1, -3, 1], ![0, 0, -4, 1],
    ![2, 1, -4, 1], ![0, 6, 1, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative050_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative050Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative050_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative050Code
        oneOneThreeUpgradeRepresentative050Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 050. -/
def oneOneThreeUpgradeRepresentative050 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative050Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative050_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative050Witnesses
  checked := oneOneThreeUpgradeRepresentative050_checked

theorem oneOneThreeUpgradeRepresentative050_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative050Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative050_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative050Code) :=
  oneOneThreeUpgradeRepresentative050.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative050Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative050_fifteen_checked⟩

/-- Escalation code for representative 051. -/
def oneOneThreeUpgradeRepresentative051Code : OneOneThreeUpgradeCode :=
  (5, 6, 12)

/-- Finite witness vectors for representative 051. -/
def oneOneThreeUpgradeRepresentative051Witnesses : Fin 55 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, -3, 1], ![3, 0, -3, 1], ![1, 5, -1, 1],
    ![2, 0, 3, 1], ![0, -1, -5, 1], ![0, -1, 4, 1], ![0, 2, 4, 1], ![1, 3, 4, 1],
    ![0, 5, -5, 1], ![0, 3, -6, 1], ![0, 4, -6, 1], ![5, 1, -6, 1], ![1, 10, -2, 1],
    ![0, 1, 6, 1], ![0, 8, 4, 1], ![2, 3, 6, 1], ![1, 0, -8, 1], ![3, -1, -8, 1],
    ![0, 6, 6, 1], ![2, 2, 7, 1], ![0, 11, -5, 1], ![0, 0, -9, 1], ![2, 1, -9, 1],
    ![1, -1, 8, 1], ![0, 13, 3, 1], ![3, 4, -9, 1], ![0, 10, 6, 1], ![1, -1, -10, 1],
    ![0, 7, -9, 1], ![0, 0, 9, 1], ![0, 14, 4, 1], ![1, 5, -10, 1], ![0, 9, -9, 1],
    ![3, 4, 9, 1], ![1, 1, -11, 1], ![2, 2, -11, 1], ![0, 7, 9, 1], ![3, -1, 10, 1],
    ![0, 18, 0, 1], ![1, 6, -11, 1], ![0, 9, 9, 1], ![0, 1, -12, 1], ![3, 0, -12, 1],
    ![1, 7, 10, 1], ![0, 19, -3, 1], ![4, 7, 10, 1], ![0, 6, -12, 1], ![1, 9, 10, 1],
    ![1, 14, 8, 1], ![3, 7, -12, 1], ![2, 11, -11, 1], ![5, 7, -12, 1], ![1, 14, -10, 1]]

theorem oneOneThreeUpgradeRepresentative051_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative051Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative051_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative051Code
        oneOneThreeUpgradeRepresentative051Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 051. -/
def oneOneThreeUpgradeRepresentative051 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative051Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative051_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative051Witnesses
  checked := oneOneThreeUpgradeRepresentative051_checked

theorem oneOneThreeUpgradeRepresentative051_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative051Code)
        ![1, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative051_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative051Code) :=
  oneOneThreeUpgradeRepresentative051.universal_of_fifteen
    ⟨![1, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative051Code)
            ![1, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative051_fifteen_checked⟩

/-- Escalation code for representative 052. -/
def oneOneThreeUpgradeRepresentative052Code : OneOneThreeUpgradeCode :=
  (5, 6, 13)

/-- Finite witness vectors for representative 052. -/
def oneOneThreeUpgradeRepresentative052Witnesses : Fin 43 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![1, 2, 1, 1], ![0, -1, -4, 1], ![0, 2, -4, 1],
    ![0, 1, 3, 1], ![1, 4, -4, 1], ![0, 5, -4, 1], ![1, 6, 2, 1], ![0, 1, -6, 1],
    ![0, 6, 3, 1], ![0, -1, 5, 1], ![0, 2, 5, 1], ![1, 1, -7, 1], ![0, 6, -6, 1],
    ![0, 5, 5, 1], ![1, 10, 2, 1], ![0, 3, 6, 1], ![0, 4, 6, 1], ![0, 11, -4, 1],
    ![0, 8, 5, 1], ![1, 5, -8, 1], ![0, 0, -9, 1], ![0, 13, -3, 1], ![2, 12, 3, 1],
    ![1, 13, -4, 1], ![1, 0, 8, 1], ![0, 11, 5, 1], ![0, 14, -4, 1], ![0, 7, -9, 1],
    ![1, 12, 5, 1], ![1, 15, 2, 1], ![0, 0, 9, 1], ![0, 9, -9, 1], ![0, 12, 6, 1],
    ![1, 7, -10, 1], ![0, 14, 5, 1], ![0, 13, 6, 1], ![2, 6, 9, 1], ![0, 7, 9, 1],
    ![0, 18, 0, 1], ![1, 15, -7, 1], ![1, 14, -8, 1]]

theorem oneOneThreeUpgradeRepresentative052_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative052Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative052_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative052Code
        oneOneThreeUpgradeRepresentative052Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 052. -/
def oneOneThreeUpgradeRepresentative052 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative052Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative052_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative052Witnesses
  checked := oneOneThreeUpgradeRepresentative052_checked

theorem oneOneThreeUpgradeRepresentative052_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative052Code)
        ![1, -1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative052_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative052Code) :=
  oneOneThreeUpgradeRepresentative052.universal_of_fifteen
    ⟨![1, -1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative052Code)
            ![1, -1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative052_fifteen_checked⟩

/-- Escalation code for representative 053. -/
def oneOneThreeUpgradeRepresentative053Code : OneOneThreeUpgradeCode :=
  (5, 6, 14)

/-- Finite witness vectors for representative 053. -/
def oneOneThreeUpgradeRepresentative053Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, -2, 1], ![0, 0, 0, 0], ![2, 1, 1, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative053_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative053Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative053_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative053Code
        oneOneThreeUpgradeRepresentative053Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 053. -/
def oneOneThreeUpgradeRepresentative053 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative053Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative053_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative053Witnesses
  checked := oneOneThreeUpgradeRepresentative053_checked

theorem oneOneThreeUpgradeRepresentative053_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative053Code)
        ![0, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative053_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative053Code) :=
  oneOneThreeUpgradeRepresentative053.universal_of_fifteen
    ⟨![0, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative053Code)
            ![0, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative053_fifteen_checked⟩

/-- Escalation code for representative 054. -/
def oneOneThreeUpgradeRepresentative054Code : OneOneThreeUpgradeCode :=
  (5, 6, 15)

/-- Finite witness vectors for representative 054. -/
def oneOneThreeUpgradeRepresentative054Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, 1, 1], ![1, -1, 2, 1], ![1, 2, 2, 1],
    ![0, 5, 1, 1], ![0, 6, -3, 1], ![0, 3, 3, 1], ![0, 4, 3, 1], ![0, 3, -6, 1],
    ![0, 4, -6, 1]]

theorem oneOneThreeUpgradeRepresentative054_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative054Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative054_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative054Code
        oneOneThreeUpgradeRepresentative054Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 054. -/
def oneOneThreeUpgradeRepresentative054 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative054Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative054_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative054Witnesses
  checked := oneOneThreeUpgradeRepresentative054_checked

theorem oneOneThreeUpgradeRepresentative054_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative054Code)
        ![0, -1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative054_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative054Code) :=
  oneOneThreeUpgradeRepresentative054.universal_of_fifteen
    ⟨![0, -1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative054Code)
            ![0, -1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative054_fifteen_checked⟩

/-- Escalation code for representative 055. -/
def oneOneThreeUpgradeRepresentative055Code : OneOneThreeUpgradeCode :=
  (5, 7, 8)

/-- Finite witness vectors for representative 055. -/
def oneOneThreeUpgradeRepresentative055Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 3, 0, 1], ![0, 0, 3, 1], ![2, 3, 2, 1],
    ![0, 3, 3, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative055_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative055Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative055_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative055Code
        oneOneThreeUpgradeRepresentative055Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 055. -/
def oneOneThreeUpgradeRepresentative055 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative055Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative055_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative055Witnesses
  checked := oneOneThreeUpgradeRepresentative055_checked

theorem oneOneThreeUpgradeRepresentative055_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative055Code)
        ![1, 1, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative055_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative055Code) :=
  oneOneThreeUpgradeRepresentative055.universal_of_fifteen
    ⟨![1, 1, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative055Code)
            ![1, 1, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative055_fifteen_checked⟩

/-- Escalation code for representative 056. -/
def oneOneThreeUpgradeRepresentative056Code : OneOneThreeUpgradeCode :=
  (5, 7, 9)

/-- Finite witness vectors for representative 056. -/
def oneOneThreeUpgradeRepresentative056Witnesses : Fin 55 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1], ![0, 0, 0, 0], ![0, 1, 2, 1], ![2, 0, -1, 2], ![1, 1, 3, 1],
    ![-1, -1, 3, 2], ![0, 2, -4, 1], ![0, 4, 1, 2], ![0, 4, -4, 1], ![0, 1, 4, 2],
    ![0, 2, 5, 1], ![0, 2, -5, 2], ![0, 4, 5, 1], ![0, 7, -2, 2], ![1, 2, 6, 1],
    ![0, 8, 1, 2], ![0, 1, -7, 1], ![-1, 2, 6, 2], ![1, 9, 4, 1], ![0, -2, 7, 2],
    ![0, 5, -7, 1], ![0, -1, -8, 2], ![0, -1, 8, 1], ![2, 10, -3, 2], ![2, 2, 8, 1],
    ![-1, 0, 8, 2], ![0, 0, -9, 1], ![0, 0, -9, 2], ![0, 0, 9, 1], ![0, 11, 4, 2],
    ![0, 3, 9, 1], ![0, 0, 9, 2], ![0, -1, -10, 1], ![-1, 0, -10, 2], ![0, 6, 9, 1],
    ![0, 6, -9, 2], ![1, 7, 9, 1], ![-1, 5, 9, 2], ![0, 9, -9, 1], ![0, -2, -11, 2],
    ![0, 7, -10, 1], ![-1, 6, -10, 2], ![0, 1, 11, 1], ![4, 14, -5, 2], ![3, 2, 11, 1],
    ![4, 11, -8, 2], ![0, 5, 11, 1], ![4, 4, -11, 2], ![0, 12, 9, 1], ![-1, 2, -12, 2],
    ![1, 1, 12, 1], ![0, 12, -9, 2], ![2, 3, 12, 1], ![1, 0, 12, 2], ![1, 5, 12, 1]]

theorem oneOneThreeUpgradeRepresentative056_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative056Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative056_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative056Code
        oneOneThreeUpgradeRepresentative056Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 056. -/
def oneOneThreeUpgradeRepresentative056 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative056Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative056_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative056Witnesses
  checked := oneOneThreeUpgradeRepresentative056_checked

theorem oneOneThreeUpgradeRepresentative056_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative056Code)
        ![-1, -3, -1, 2] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative056_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative056Code) :=
  oneOneThreeUpgradeRepresentative056.universal_of_fifteen
    ⟨![-1, -3, -1, 2],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative056Code)
            ![-1, -3, -1, 2]).symm.trans
        oneOneThreeUpgradeRepresentative056_fifteen_checked⟩

/-- Escalation code for representative 057. -/
def oneOneThreeUpgradeRepresentative057Code : OneOneThreeUpgradeCode :=
  (5, 7, 10)

/-- Finite witness vectors for representative 057. -/
def oneOneThreeUpgradeRepresentative057Witnesses : Fin 51 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, -2, 1], ![1, 1, -3, 1], ![0, 4, -2, 1],
    ![0, 5, 1, 1], ![0, -1, 4, 1], ![0, -1, -5, 1], ![1, 6, 2, 1], ![2, 2, -5, 1],
    ![1, 8, 0, 1], ![2, 4, -5, 1], ![0, 9, 0, 1], ![3, 5, -5, 1], ![0, 7, 4, 1],
    ![0, 7, -5, 1], ![0, 8, 4, 1], ![0, 8, -5, 1], ![0, 11, -2, 1], ![0, 2, 7, 1],
    ![0, 1, -8, 1], ![0, 4, 7, 1], ![1, 12, 2, 1], ![2, 5, 7, 1], ![0, 5, -8, 1],
    ![0, 0, -9, 1], ![2, 9, 6, 1], ![0, 3, -9, 1], ![1, 10, 6, 1], ![0, 0, 9, 1],
    ![0, 15, 0, 1], ![0, 3, 9, 1], ![1, 15, 2, 1], ![1, 7, -9, 1], ![0, 10, -8, 1],
    ![0, 6, 9, 1], ![0, 1, 10, 1], ![0, 9, -9, 1], ![1, 17, 0, 1], ![0, 2, -11, 1],
    ![0, 5, 10, 1], ![0, 4, -11, 1], ![0, 18, 0, 1], ![1, 0, 11, 1], ![0, 17, 4, 1],
    ![0, 12, -9, 1], ![0, 14, -8, 1], ![0, 19, 1, 1], ![2, 3, -12, 1], ![0, 12, 9, 1],
    ![0, 10, 10, 1]]

theorem oneOneThreeUpgradeRepresentative057_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative057Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative057_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative057Code
        oneOneThreeUpgradeRepresentative057Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 057. -/
def oneOneThreeUpgradeRepresentative057 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative057Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative057_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative057Witnesses
  checked := oneOneThreeUpgradeRepresentative057_checked

theorem oneOneThreeUpgradeRepresentative057_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative057Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative057_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative057Code) :=
  oneOneThreeUpgradeRepresentative057.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative057Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative057_fifteen_checked⟩

/-- Escalation code for representative 058. -/
def oneOneThreeUpgradeRepresentative058Code : OneOneThreeUpgradeCode :=
  (5, 7, 11)

/-- Finite witness vectors for representative 058. -/
def oneOneThreeUpgradeRepresentative058Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![0, 0, 1, 2], ![0, 0, -4, 1]]

theorem oneOneThreeUpgradeRepresentative058_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative058Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative058_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative058Code
        oneOneThreeUpgradeRepresentative058Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 058. -/
def oneOneThreeUpgradeRepresentative058 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative058Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative058_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative058Witnesses
  checked := oneOneThreeUpgradeRepresentative058_checked

theorem oneOneThreeUpgradeRepresentative058_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative058Code)
        ![-1, -2, -2, 2] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative058_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative058Code) :=
  oneOneThreeUpgradeRepresentative058.universal_of_fifteen
    ⟨![-1, -2, -2, 2],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative058Code)
            ![-1, -2, -2, 2]).symm.trans
        oneOneThreeUpgradeRepresentative058_fifteen_checked⟩

/-- Escalation code for representative 059. -/
def oneOneThreeUpgradeRepresentative059Code : OneOneThreeUpgradeCode :=
  (5, 7, 12)

/-- Finite witness vectors for representative 059. -/
def oneOneThreeUpgradeRepresentative059Witnesses : Fin 35 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, 2, 1], ![0, 4, -1, 1], ![0, 1, -4, 1],
    ![1, 1, 3, 1], ![0, 6, 0, 1], ![1, 6, 1, 1], ![0, 5, -4, 1], ![1, 5, 3, 1],
    ![0, 7, 2, 1], ![0, 1, 5, 1], ![0, 8, 2, 1], ![0, -1, -7, 1], ![1, 5, -6, 1],
    ![0, 5, 5, 1], ![1, 2, 6, 1], ![0, 11, -1, 1], ![0, 10, -4, 1], ![1, 10, 3, 1],
    ![0, 12, 0, 1], ![0, 7, -7, 1], ![2, 9, -6, 1], ![0, 0, -9, 1], ![1, 6, -8, 1],
    ![0, 3, -9, 1], ![0, 2, 8, 1], ![2, 14, -1, 1], ![0, 4, 8, 1], ![0, 6, -9, 1],
    ![0, 2, -10, 1], ![0, 0, 9, 1], ![0, 4, -10, 1], ![0, 3, 9, 1], ![1, 16, 0, 1]]

theorem oneOneThreeUpgradeRepresentative059_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative059Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative059_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative059Code
        oneOneThreeUpgradeRepresentative059Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 059. -/
def oneOneThreeUpgradeRepresentative059 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative059Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative059_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative059Witnesses
  checked := oneOneThreeUpgradeRepresentative059_checked

theorem oneOneThreeUpgradeRepresentative059_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative059Code)
        ![0, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative059_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative059Code) :=
  oneOneThreeUpgradeRepresentative059.universal_of_fifteen
    ⟨![0, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative059Code)
            ![0, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative059_fifteen_checked⟩

/-- Escalation code for representative 060. -/
def oneOneThreeUpgradeRepresentative060Code : OneOneThreeUpgradeCode :=
  (5, 7, 13)

/-- Finite witness vectors for representative 060. -/
def oneOneThreeUpgradeRepresentative060Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![0, 0, 0, 0], ![0, 2, 1, 1], ![0, 2, -1, 2], ![0, 4, 1, 1],
    ![0, -1, 2, 2], ![0, 1, -5, 1], ![2, 4, -3, 2], ![0, 1, 4, 1], ![-1, 1, 3, 2],
    ![0, 5, -5, 1], ![2, 2, 3, 2], ![0, 5, 4, 1], ![0, 7, -4, 2], ![2, 7, -5, 1],
    ![0, -2, 5, 2], ![1, 1, 6, 1], ![0, 9, 0, 2], ![0, 2, -8, 1], ![0, 0, -9, 2],
    ![0, -1, 7, 1], ![1, 0, 6, 2], ![0, 0, -9, 1]]

theorem oneOneThreeUpgradeRepresentative060_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative060Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative060_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative060Code
        oneOneThreeUpgradeRepresentative060Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 060. -/
def oneOneThreeUpgradeRepresentative060 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative060Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative060_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative060Witnesses
  checked := oneOneThreeUpgradeRepresentative060_checked

theorem oneOneThreeUpgradeRepresentative060_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative060Code)
        ![-1, -2, 0, 2] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative060_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative060Code) :=
  oneOneThreeUpgradeRepresentative060.universal_of_fifteen
    ⟨![-1, -2, 0, 2],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative060Code)
            ![-1, -2, 0, 2]).symm.trans
        oneOneThreeUpgradeRepresentative060_fifteen_checked⟩

/-- Escalation code for representative 061. -/
def oneOneThreeUpgradeRepresentative061Code : OneOneThreeUpgradeCode :=
  (5, 7, 14)

/-- Finite witness vectors for representative 061. -/
def oneOneThreeUpgradeRepresentative061Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, -2, 1]]

theorem oneOneThreeUpgradeRepresentative061_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative061Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative061_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative061Code
        oneOneThreeUpgradeRepresentative061Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 061. -/
def oneOneThreeUpgradeRepresentative061 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative061Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative061_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative061Witnesses
  checked := oneOneThreeUpgradeRepresentative061_checked

theorem oneOneThreeUpgradeRepresentative061_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative061Code)
        ![0, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative061_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative061Code) :=
  oneOneThreeUpgradeRepresentative061.universal_of_fifteen
    ⟨![0, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative061Code)
            ![0, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative061_fifteen_checked⟩

/-- Escalation code for representative 062. -/
def oneOneThreeUpgradeRepresentative062Code : OneOneThreeUpgradeCode :=
  (5, 8, 8)

/-- Finite witness vectors for representative 062. -/
def oneOneThreeUpgradeRepresentative062Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1], ![0, 0, 0, 0], ![2, 0, 2, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative062_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative062Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative062_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative062Code
        oneOneThreeUpgradeRepresentative062Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 062. -/
def oneOneThreeUpgradeRepresentative062 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative062Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative062_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative062Witnesses
  checked := oneOneThreeUpgradeRepresentative062_checked

theorem oneOneThreeUpgradeRepresentative062_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative062Code)
        ![0, -1, 2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative062_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative062Code) :=
  oneOneThreeUpgradeRepresentative062.universal_of_fifteen
    ⟨![0, -1, 2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative062Code)
            ![0, -1, 2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative062_fifteen_checked⟩

/-- Escalation code for representative 063. -/
def oneOneThreeUpgradeRepresentative063Code : OneOneThreeUpgradeCode :=
  (5, 8, 9)

/-- Finite witness vectors for representative 063. -/
def oneOneThreeUpgradeRepresentative063Witnesses : Fin 27 → (Fin 4 → ℤ) :=
  ![![0, -2, 1, 1], ![0, 0, 0, 0], ![1, 2, 1, 1], ![0, -1, 3, 1], ![0, 2, -3, 1],
    ![0, 3, -3, 1], ![1, 0, 4, 1], ![2, 1, 4, 1], ![1, 0, -5, 1], ![0, 7, 1, 1],
    ![0, 6, 3, 1], ![0, -1, -6, 1], ![1, 8, -2, 1], ![0, 9, 0, 1], ![0, 2, 6, 1],
    ![0, 3, 6, 1], ![0, 10, 1, 1], ![1, -1, 7, 1], ![0, 6, -6, 1], ![1, 9, 4, 1],
    ![0, -2, -8, 1], ![0, 1, -8, 1], ![0, 8, -6, 1], ![1, 1, 8, 1], ![0, 4, -8, 1],
    ![0, 13, 1, 1], ![0, 0, -9, 1]]

theorem oneOneThreeUpgradeRepresentative063_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative063Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative063_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative063Code
        oneOneThreeUpgradeRepresentative063Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 063. -/
def oneOneThreeUpgradeRepresentative063 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative063Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative063_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative063Witnesses
  checked := oneOneThreeUpgradeRepresentative063_checked

theorem oneOneThreeUpgradeRepresentative063_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative063Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative063_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative063Code) :=
  oneOneThreeUpgradeRepresentative063.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative063Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative063_fifteen_checked⟩

/-- Escalation code for representative 064. -/
def oneOneThreeUpgradeRepresentative064Code : OneOneThreeUpgradeCode :=
  (5, 8, 10)

/-- Finite witness vectors for representative 064. -/
def oneOneThreeUpgradeRepresentative064Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, -3, 1], ![2, 0, -3, 1], ![0, -2, -4, 1],
    ![0, 1, -4, 1], ![0, 3, 3, 1], ![1, -2, -5, 1], ![0, 4, -4, 1], ![0, -2, 5, 1],
    ![0, 1, 5, 1], ![1, 2, 5, 1], ![0, 2, -6, 1], ![0, -1, 6, 1], ![2, 0, 6, 1],
    ![1, 0, -7, 1], ![1, 7, -5, 1], ![3, 3, 6, 1], ![0, 7, 5, 1], ![2, 4, -7, 1],
    ![0, 6, 6, 1], ![7, 0, -7, 1], ![0, 11, 3, 1]]

theorem oneOneThreeUpgradeRepresentative064_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative064Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative064_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative064Code
        oneOneThreeUpgradeRepresentative064Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 064. -/
def oneOneThreeUpgradeRepresentative064 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative064Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative064_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative064Witnesses
  checked := oneOneThreeUpgradeRepresentative064_checked

theorem oneOneThreeUpgradeRepresentative064_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative064Code)
        ![3, -2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative064_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative064Code) :=
  oneOneThreeUpgradeRepresentative064.universal_of_fifteen
    ⟨![3, -2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative064Code)
            ![3, -2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative064_fifteen_checked⟩

/-- Escalation code for representative 065. -/
def oneOneThreeUpgradeRepresentative065Code : OneOneThreeUpgradeCode :=
  (5, 8, 11)

/-- Finite witness vectors for representative 065. -/
def oneOneThreeUpgradeRepresentative065Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative065_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative065Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative065_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative065Code
        oneOneThreeUpgradeRepresentative065Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 065. -/
def oneOneThreeUpgradeRepresentative065 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative065Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative065_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative065Witnesses
  checked := oneOneThreeUpgradeRepresentative065_checked

theorem oneOneThreeUpgradeRepresentative065_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative065Code)
        ![2, -1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative065_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative065Code) :=
  oneOneThreeUpgradeRepresentative065.universal_of_fifteen
    ⟨![2, -1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative065Code)
            ![2, -1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative065_fifteen_checked⟩

/-- Escalation code for representative 066. -/
def oneOneThreeUpgradeRepresentative066Code : OneOneThreeUpgradeCode :=
  (5, 8, 12)

/-- Finite witness vectors for representative 066. -/
def oneOneThreeUpgradeRepresentative066Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, -2, -2, 1], ![0, 0, 0, 0], ![1, -2, 2, 1], ![0, 2, -3, 1], ![0, -1, 3, 1],
    ![0, 5, 0, 1], ![1, -1, -5, 1]]

theorem oneOneThreeUpgradeRepresentative066_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative066Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative066_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative066Code
        oneOneThreeUpgradeRepresentative066Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 066. -/
def oneOneThreeUpgradeRepresentative066 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative066Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative066_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative066Witnesses
  checked := oneOneThreeUpgradeRepresentative066_checked

theorem oneOneThreeUpgradeRepresentative066_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative066Code)
        ![0, 1, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative066_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative066Code) :=
  oneOneThreeUpgradeRepresentative066.universal_of_fifteen
    ⟨![0, 1, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative066Code)
            ![0, 1, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative066_fifteen_checked⟩

/-- Escalation code for representative 067. -/
def oneOneThreeUpgradeRepresentative067Code : OneOneThreeUpgradeCode :=
  (6, 6, 8)

/-- Finite witness vectors for representative 067. -/
def oneOneThreeUpgradeRepresentative067Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative067_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative067Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative067_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative067Code
        oneOneThreeUpgradeRepresentative067Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 067. -/
def oneOneThreeUpgradeRepresentative067 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative067Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative067_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative067Witnesses
  checked := oneOneThreeUpgradeRepresentative067_checked

theorem oneOneThreeUpgradeRepresentative067_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative067Code)
        ![1, 1, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative067_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative067Code) :=
  oneOneThreeUpgradeRepresentative067.universal_of_fifteen
    ⟨![1, 1, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative067Code)
            ![1, 1, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative067_fifteen_checked⟩

/-- Escalation code for representative 068. -/
def oneOneThreeUpgradeRepresentative068Code : OneOneThreeUpgradeCode :=
  (6, 6, 9)

/-- Finite witness vectors for representative 068. -/
def oneOneThreeUpgradeRepresentative068Witnesses : Fin 63 → (Fin 4 → ℤ) :=
  ![![-1, -1, -1, 1], ![0, 0, 0, 0], ![-1, 3, 1, 1], ![-1, 4, 1, 1], ![-1, 5, -1, 1],
    ![0, 3, 3, 1], ![-1, 1, 4, 1], ![0, 7, 0, 1], ![-1, 1, -5, 1], ![-1, 8, -1, 1],
    ![0, 8, -2, 1], ![-1, 6, 4, 1], ![-1, 9, -2, 1], ![-1, 6, -5, 1], ![0, 4, -6, 1],
    ![1, 8, 4, 1], ![-1, 11, -1, 1], ![-1, 0, 7, 1], ![0, 2, 7, 1], ![-1, 10, 4, 1],
    ![1, 7, 6, 1], ![-1, 10, -5, 1], ![-1, -1, 8, 1], ![-1, 2, 8, 1], ![-1, 7, 7, 1],
    ![-1, 14, -1, 1], ![-1, 5, 8, 1], ![2, 5, 8, 1], ![-1, 9, 7, 1], ![1, 4, -9, 1],
    ![0, 12, -6, 1], ![-1, 8, 8, 1], ![-1, -1, -10, 1], ![-1, 2, -10, 1], ![-1, 15, 4, 1],
    ![0, 7, 9, 1], ![-1, 3, 10, 1], ![-1, 4, 10, 1], ![-1, 11, 8, 1], ![-1, 0, -11, 1],
    ![0, 2, -11, 1], ![-1, 8, -10, 1], ![-1, 13, -8, 1], ![0, 5, -11, 1], ![1, 17, -5, 1],
    ![1, 12, -9, 1], ![-1, 7, -11, 1], ![-1, 14, 8, 1], ![-1, 11, -10, 1],
    ![-1, 16, 7, 1], ![-1, 9, -11, 1], ![0, 3, 12, 1], ![-1, 19, -5, 1], ![-1, 12, 10, 1],
    ![-1, 21, 1, 1], ![0, 11, -11, 1], ![-1, 13, 10, 1], ![-1, 14, -10, 1],
    ![-1, 1, 13, 1], ![-1, 22, 1, 1], ![0, 10, -12, 1], ![3, 14, 10, 1], ![0, 22, 3, 1]]

theorem oneOneThreeUpgradeRepresentative068_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative068Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative068_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative068Code
        oneOneThreeUpgradeRepresentative068Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 068. -/
def oneOneThreeUpgradeRepresentative068 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative068Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative068_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative068Witnesses
  checked := oneOneThreeUpgradeRepresentative068_checked

theorem oneOneThreeUpgradeRepresentative068_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative068Code)
        ![-1, 0, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative068_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative068Code) :=
  oneOneThreeUpgradeRepresentative068.universal_of_fifteen
    ⟨![-1, 0, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative068Code)
            ![-1, 0, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative068_fifteen_checked⟩

/-- Escalation code for representative 069. -/
def oneOneThreeUpgradeRepresentative069Code : OneOneThreeUpgradeCode :=
  (6, 6, 10)

/-- Finite witness vectors for representative 069. -/
def oneOneThreeUpgradeRepresentative069Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![-1, 0, -1, 1], ![0, 0, 0, 0], ![-1, 1, 2, 1], ![1, 1, -3, 1], ![0, 1, 3, 1],
    ![0, 4, -3, 1], ![-1, -1, 4, 1], ![-1, -1, -5, 1], ![-1, 2, -5, 1], ![0, 6, 3, 1],
    ![-1, 5, 4, 1], ![-1, 3, 5, 1], ![-1, 4, 5, 1], ![2, 4, 5, 1], ![1, 1, 6, 1]]

theorem oneOneThreeUpgradeRepresentative069_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative069Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative069_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative069Code
        oneOneThreeUpgradeRepresentative069Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 069. -/
def oneOneThreeUpgradeRepresentative069 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative069Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative069_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative069Witnesses
  checked := oneOneThreeUpgradeRepresentative069_checked

theorem oneOneThreeUpgradeRepresentative069_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative069Code)
        ![0, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative069_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative069Code) :=
  oneOneThreeUpgradeRepresentative069.universal_of_fifteen
    ⟨![0, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative069Code)
            ![0, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative069_fifteen_checked⟩

/-- Escalation code for representative 070. -/
def oneOneThreeUpgradeRepresentative070Code : OneOneThreeUpgradeCode :=
  (6, 6, 11)

/-- Finite witness vectors for representative 070. -/
def oneOneThreeUpgradeRepresentative070Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![1, 4, 0, 1], ![0, 0, -4, 1],
    ![1, 4, -3, 1]]

theorem oneOneThreeUpgradeRepresentative070_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative070Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative070_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative070Code
        oneOneThreeUpgradeRepresentative070Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 070. -/
def oneOneThreeUpgradeRepresentative070 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative070Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative070_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative070Witnesses
  checked := oneOneThreeUpgradeRepresentative070_checked

theorem oneOneThreeUpgradeRepresentative070_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative070Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative070_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative070Code) :=
  oneOneThreeUpgradeRepresentative070.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative070Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative070_fifteen_checked⟩

/-- Escalation code for representative 071. -/
def oneOneThreeUpgradeRepresentative071Code : OneOneThreeUpgradeCode :=
  (6, 6, 12)

/-- Finite witness vectors for representative 071. -/
def oneOneThreeUpgradeRepresentative071Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![-1, -1, 2, 1], ![-1, 2, 2, 1], ![2, 2, 2, 1],
    ![1, 1, 3, 1], ![-1, 0, -5, 1], ![-1, 0, 4, 1], ![0, 2, 4, 1], ![1, 7, -3, 1],
    ![0, 5, -5, 1]]

theorem oneOneThreeUpgradeRepresentative071_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative071Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative071_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative071Code
        oneOneThreeUpgradeRepresentative071Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 071. -/
def oneOneThreeUpgradeRepresentative071 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative071Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative071_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative071Witnesses
  checked := oneOneThreeUpgradeRepresentative071_checked

theorem oneOneThreeUpgradeRepresentative071_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative071Code)
        ![-1, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative071_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative071Code) :=
  oneOneThreeUpgradeRepresentative071.universal_of_fifteen
    ⟨![-1, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative071Code)
            ![-1, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative071_fifteen_checked⟩

/-- Escalation code for representative 072. -/
def oneOneThreeUpgradeRepresentative072Code : OneOneThreeUpgradeCode :=
  (6, 6, 13)

/-- Finite witness vectors for representative 072. -/
def oneOneThreeUpgradeRepresentative072Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![0, 0, 0, 0], ![1, 1, -3, 1], ![-1, 0, -4, 1], ![-1, 3, 2, 1],
    ![-1, 4, 2, 1], ![2, 4, 2, 1], ![0, 5, -4, 1], ![3, 3, 3, 1], ![-1, 8, -2, 1],
    ![-1, 7, -4, 1], ![-1, 0, 5, 1], ![0, 2, 5, 1], ![-1, 10, -1, 1], ![-1, 3, -7, 1],
    ![-1, 4, -7, 1], ![-1, 11, -2, 1], ![0, 3, 6, 1], ![-1, 7, 5, 1], ![0, 11, -4, 1],
    ![-1, -1, 7, 1], ![-1, 2, 7, 1], ![-1, 9, 5, 1], ![0, 13, -3, 1], ![-1, 5, 7, 1],
    ![-1, 14, -2, 1], ![-1, 1, 8, 1], ![0, 11, 5, 1], ![-1, 1, -10, 1], ![-1, 8, 7, 1],
    ![1, 5, 8, 1]]

theorem oneOneThreeUpgradeRepresentative072_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative072Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative072_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative072Code
        oneOneThreeUpgradeRepresentative072Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 072. -/
def oneOneThreeUpgradeRepresentative072 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative072Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative072_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative072Witnesses
  checked := oneOneThreeUpgradeRepresentative072_checked

theorem oneOneThreeUpgradeRepresentative072_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative072Code)
        ![-1, 2, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative072_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative072Code) :=
  oneOneThreeUpgradeRepresentative072.universal_of_fifteen
    ⟨![-1, 2, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative072Code)
            ![-1, 2, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative072_fifteen_checked⟩

/-- Escalation code for representative 073. -/
def oneOneThreeUpgradeRepresentative073Code : OneOneThreeUpgradeCode :=
  (6, 6, 14)

/-- Finite witness vectors for representative 073. -/
def oneOneThreeUpgradeRepresentative073Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative073_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative073Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative073_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative073Code
        oneOneThreeUpgradeRepresentative073Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 073. -/
def oneOneThreeUpgradeRepresentative073 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative073Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative073_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative073Witnesses
  checked := oneOneThreeUpgradeRepresentative073_checked

theorem oneOneThreeUpgradeRepresentative073_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative073Code)
        ![0, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative073_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative073Code) :=
  oneOneThreeUpgradeRepresentative073.universal_of_fifteen
    ⟨![0, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative073Code)
            ![0, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative073_fifteen_checked⟩

/-- Escalation code for representative 074. -/
def oneOneThreeUpgradeRepresentative074Code : OneOneThreeUpgradeCode :=
  (6, 7, 8)

/-- Finite witness vectors for representative 074. -/
def oneOneThreeUpgradeRepresentative074Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![-1, -1, -1, 1], ![0, 0, 0, 0], ![0, 3, 0, 1], ![-1, 4, 0, 1], ![-1, 2, 3, 1]]

theorem oneOneThreeUpgradeRepresentative074_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative074Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative074_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative074Code
        oneOneThreeUpgradeRepresentative074Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 074. -/
def oneOneThreeUpgradeRepresentative074 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative074Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative074_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative074Witnesses
  checked := oneOneThreeUpgradeRepresentative074_checked

theorem oneOneThreeUpgradeRepresentative074_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative074Code)
        ![-1, -1, 2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative074_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative074Code) :=
  oneOneThreeUpgradeRepresentative074.universal_of_fifteen
    ⟨![-1, -1, 2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative074Code)
            ![-1, -1, 2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative074_fifteen_checked⟩

/-- Escalation code for representative 075. -/
def oneOneThreeUpgradeRepresentative075Code : OneOneThreeUpgradeCode :=
  (6, 7, 9)

/-- Finite witness vectors for representative 075. -/
def oneOneThreeUpgradeRepresentative075Witnesses : Fin 43 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1], ![0, 0, 0, 0], ![0, 1, 2, 1], ![-1, -1, 3, 1], ![2, -1, 3, 1],
    ![1, -1, -4, 1], ![0, 2, -4, 1], ![-1, 5, -3, 1], ![0, 4, -4, 1], ![1, -1, 5, 1],
    ![0, 2, 5, 1], ![-1, -1, -6, 1], ![0, 4, 5, 1], ![-1, 1, 6, 1], ![2, 1, 6, 1],
    ![1, 3, 6, 1], ![0, 1, -7, 1], ![-1, 0, 7, 1], ![2, 0, 7, 1], ![-1, 3, 7, 1],
    ![0, 5, -7, 1], ![-1, 8, -6, 1], ![0, -1, 8, 1], ![-1, 6, 7, 1], ![2, 6, 7, 1],
    ![1, 9, 6, 1], ![0, 0, -9, 1], ![-1, 2, -9, 1], ![0, 0, 9, 1], ![-1, 2, 9, 1],
    ![0, 3, 9, 1], ![-1, 4, 9, 1], ![0, -1, -10, 1], ![1, 1, -10, 1], ![0, 6, 9, 1],
    ![3, 2, -10, 1], ![4, 2, -10, 1], ![-1, 12, 7, 1], ![0, 9, -9, 1], ![-1, 0, -11, 1],
    ![0, 7, -10, 1], ![-1, 3, -11, 1], ![0, 1, 11, 1]]

theorem oneOneThreeUpgradeRepresentative075_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative075Code = true := by
  decide +kernel

end Freely290
