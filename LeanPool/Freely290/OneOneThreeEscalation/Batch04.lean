/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeEscalation.Batch01
public import LeanPool.Freely290.OneOneThreeEscalation.Batch02
public import LeanPool.Freely290.OneOneThreeEscalation.Batch03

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

theorem oneOneThreeUpgradeRepresentative075_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative075Code
        oneOneThreeUpgradeRepresentative075Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 075. -/
def oneOneThreeUpgradeRepresentative075 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative075Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative075_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative075Witnesses
  checked := oneOneThreeUpgradeRepresentative075_checked

theorem oneOneThreeUpgradeRepresentative075_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative075Code)
        ![-1, 0, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative075_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative075Code) :=
  oneOneThreeUpgradeRepresentative075.universal_of_fifteen
    ⟨![-1, 0, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative075Code)
            ![-1, 0, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative075_fifteen_checked⟩

/-- Escalation code for representative 076. -/
def oneOneThreeUpgradeRepresentative076Code : OneOneThreeUpgradeCode :=
  (6, 7, 10)

/-- Finite witness vectors for representative 076. -/
def oneOneThreeUpgradeRepresentative076Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  ![![-1, 0, -1, 1], ![0, 0, 0, 0], ![-1, -1, -3, 1], ![-1, 4, 0, 1], ![-1, 1, 3, 1],
    ![0, 5, 1, 1], ![-1, 6, -1, 1], ![0, -1, -5, 1], ![-1, 5, 3, 1], ![1, 7, -2, 1],
    ![-1, 7, -3, 1], ![-1, 1, -6, 1], ![-1, 8, -3, 1], ![-1, -1, 6, 1], ![0, 7, 4, 1],
    ![-1, 5, -6, 1], ![0, 8, 4, 1], ![-1, 11, 0, 1], ![-1, 10, 3, 1], ![0, 2, 7, 1],
    ![-1, 12, -1, 1], ![-1, 7, 6, 1], ![1, 10, -5, 1], ![-1, 0, 8, 1], ![0, 5, -8, 1],
    ![-1, 3, 8, 1], ![-1, 2, -9, 1], ![0, 3, -9, 1], ![-1, 4, -9, 1], ![-1, 6, 8, 1],
    ![-1, 2, 9, 1], ![-1, 0, -10, 1], ![-1, 4, 9, 1], ![-1, 3, -10, 1], ![0, 10, -8, 1],
    ![-1, 9, 8, 1], ![-1, 16, -3, 1], ![-1, 6, -10, 1], ![1, -1, -11, 1]]

theorem oneOneThreeUpgradeRepresentative076_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative076Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative076_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative076Code
        oneOneThreeUpgradeRepresentative076Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 076. -/
def oneOneThreeUpgradeRepresentative076 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative076Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative076_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative076Witnesses
  checked := oneOneThreeUpgradeRepresentative076_checked

theorem oneOneThreeUpgradeRepresentative076_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative076Code)
        ![-1, 2, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative076_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative076Code) :=
  oneOneThreeUpgradeRepresentative076.universal_of_fifteen
    ⟨![-1, 2, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative076Code)
            ![-1, 2, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative076_fifteen_checked⟩

/-- Escalation code for representative 077. -/
def oneOneThreeUpgradeRepresentative077Code : OneOneThreeUpgradeCode :=
  (6, 7, 11)

/-- Finite witness vectors for representative 077. -/
def oneOneThreeUpgradeRepresentative077Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative077_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative077Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative077_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative077Code
        oneOneThreeUpgradeRepresentative077Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 077. -/
def oneOneThreeUpgradeRepresentative077 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative077Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative077_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative077Witnesses
  checked := oneOneThreeUpgradeRepresentative077_checked

theorem oneOneThreeUpgradeRepresentative077_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative077Code)
        ![-1, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative077_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative077Code) :=
  oneOneThreeUpgradeRepresentative077.universal_of_fifteen
    ⟨![-1, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative077Code)
            ![-1, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative077_fifteen_checked⟩

/-- Escalation code for representative 078. -/
def oneOneThreeUpgradeRepresentative078Code : OneOneThreeUpgradeCode :=
  (6, 7, 12)

/-- Finite witness vectors for representative 078. -/
def oneOneThreeUpgradeRepresentative078Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![-1, 1, -3, 1], ![-1, 4, 0, 1], ![-1, -1, 3, 1],
    ![1, 2, -4, 1], ![-1, 0, -5, 1], ![-1, 0, 4, 1], ![-1, 3, -5, 1], ![-1, -1, -6, 1],
    ![0, 7, 2, 1], ![0, 1, 5, 1], ![-1, 6, -5, 1], ![-1, 6, 4, 1], ![-1, 8, 3, 1],
    ![-1, 1, 6, 1], ![-1, 10, -3, 1], ![-1, 7, -6, 1], ![-1, 9, -5, 1], ![-1, 5, 6, 1],
    ![0, 12, 0, 1], ![0, 7, -7, 1], ![1, 12, -3, 1]]

theorem oneOneThreeUpgradeRepresentative078_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative078Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative078_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative078Code
        oneOneThreeUpgradeRepresentative078Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 078. -/
def oneOneThreeUpgradeRepresentative078 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative078Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative078_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative078Witnesses
  checked := oneOneThreeUpgradeRepresentative078_checked

theorem oneOneThreeUpgradeRepresentative078_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative078Code)
        ![-1, 2, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative078_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative078Code) :=
  oneOneThreeUpgradeRepresentative078.universal_of_fifteen
    ⟨![-1, 2, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative078Code)
            ![-1, 2, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative078_fifteen_checked⟩

/-- Escalation code for representative 079. -/
def oneOneThreeUpgradeRepresentative079Code : OneOneThreeUpgradeCode :=
  (6, 7, 13)

/-- Finite witness vectors for representative 079. -/
def oneOneThreeUpgradeRepresentative079Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![0, 0, 0, 0], ![0, 2, 1, 1], ![-1, 0, -4, 1], ![0, 4, 1, 1],
    ![-1, 1, 3, 1], ![0, 1, -5, 1], ![1, 2, -5, 1], ![0, 1, 4, 1], ![-1, 1, -6, 1],
    ![0, 5, -5, 1]]

theorem oneOneThreeUpgradeRepresentative079_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative079Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative079_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative079Code
        oneOneThreeUpgradeRepresentative079Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 079. -/
def oneOneThreeUpgradeRepresentative079 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative079Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative079_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative079Witnesses
  checked := oneOneThreeUpgradeRepresentative079_checked

theorem oneOneThreeUpgradeRepresentative079_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative079Code)
        ![-1, -1, -3, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative079_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative079Code) :=
  oneOneThreeUpgradeRepresentative079.universal_of_fifteen
    ⟨![-1, -1, -3, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative079Code)
            ![-1, -1, -3, 1]).symm.trans
        oneOneThreeUpgradeRepresentative079_fifteen_checked⟩

/-- Escalation code for representative 080. -/
def oneOneThreeUpgradeRepresentative080Code : OneOneThreeUpgradeCode :=
  (6, 8, 8)

/-- Finite witness vectors for representative 080. -/
def oneOneThreeUpgradeRepresentative080Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative080_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative080Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative080_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative080Code
        oneOneThreeUpgradeRepresentative080Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 080. -/
def oneOneThreeUpgradeRepresentative080 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative080Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative080_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative080Witnesses
  checked := oneOneThreeUpgradeRepresentative080_checked

theorem oneOneThreeUpgradeRepresentative080_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative080Code)
        ![0, -1, 2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative080_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative080Code) :=
  oneOneThreeUpgradeRepresentative080.universal_of_fifteen
    ⟨![0, -1, 2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative080Code)
            ![0, -1, 2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative080_fifteen_checked⟩

/-- Escalation code for representative 081. -/
def oneOneThreeUpgradeRepresentative081Code : OneOneThreeUpgradeCode :=
  (6, 8, 9)

/-- Finite witness vectors for representative 081. -/
def oneOneThreeUpgradeRepresentative081Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![-1, -1, 1, 1], ![0, 0, 0, 0], ![-1, 1, 2, 1], ![0, -1, 3, 1], ![0, 2, -3, 1],
    ![-1, 4, 2, 1], ![-1, 5, -2, 1], ![-1, 2, 4, 1], ![-1, 3, 4, 1], ![-1, 2, -5, 1],
    ![-1, 3, -5, 1], ![-1, 8, 1, 1], ![2, 8, 1, 1], ![0, 9, 0, 1], ![-1, 9, -2, 1]]

theorem oneOneThreeUpgradeRepresentative081_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative081Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative081_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative081Code
        oneOneThreeUpgradeRepresentative081Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 081. -/
def oneOneThreeUpgradeRepresentative081 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative081Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative081_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative081Witnesses
  checked := oneOneThreeUpgradeRepresentative081_checked

theorem oneOneThreeUpgradeRepresentative081_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative081Code)
        ![-1, -2, 2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative081_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative081Code) :=
  oneOneThreeUpgradeRepresentative081.universal_of_fifteen
    ⟨![-1, -2, 2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative081Code)
            ![-1, -2, 2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative081_fifteen_checked⟩

/-- Escalation code for representative 082. -/
def oneOneThreeUpgradeRepresentative082Code : OneOneThreeUpgradeCode :=
  (6, 8, 10)

/-- Finite witness vectors for representative 082. -/
def oneOneThreeUpgradeRepresentative082Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![-1, -2, 1, 1], ![0, 0, 0, 0], ![0, -1, -3, 1]]

theorem oneOneThreeUpgradeRepresentative082_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative082Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative082_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative082Code
        oneOneThreeUpgradeRepresentative082Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 082. -/
def oneOneThreeUpgradeRepresentative082 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative082Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative082_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative082Witnesses
  checked := oneOneThreeUpgradeRepresentative082_checked

theorem oneOneThreeUpgradeRepresentative082_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative082Code)
        ![-1, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative082_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative082Code) :=
  oneOneThreeUpgradeRepresentative082.universal_of_fifteen
    ⟨![-1, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative082Code)
            ![-1, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative082_fifteen_checked⟩

/-- Escalation code for representative 083. -/
def oneOneThreeUpgradeRepresentative083Code : OneOneThreeUpgradeCode :=
  (6, 8, 11)

/-- Finite witness vectors for representative 083. -/
def oneOneThreeUpgradeRepresentative083Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative083_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative083Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative083_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative083Code
        oneOneThreeUpgradeRepresentative083Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 083. -/
def oneOneThreeUpgradeRepresentative083 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative083Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative083_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative083Witnesses
  checked := oneOneThreeUpgradeRepresentative083_checked

theorem oneOneThreeUpgradeRepresentative083_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative083Code)
        ![1, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative083_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative083Code) :=
  oneOneThreeUpgradeRepresentative083.universal_of_fifteen
    ⟨![1, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative083Code)
            ![1, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative083_fifteen_checked⟩

/-- Escalation code for representative 084. -/
def oneOneThreeUpgradeRepresentative084Code : OneOneThreeUpgradeCode :=
  (7, 7, 8)

/-- Finite witness vectors for representative 084. -/
def oneOneThreeUpgradeRepresentative084Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 3, 0, 1]]

theorem oneOneThreeUpgradeRepresentative084_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative084Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative084_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative084Code
        oneOneThreeUpgradeRepresentative084Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 084. -/
def oneOneThreeUpgradeRepresentative084 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative084Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative084_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative084Witnesses
  checked := oneOneThreeUpgradeRepresentative084_checked

theorem oneOneThreeUpgradeRepresentative084_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative084Code)
        ![-3, 0, 0, 2] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative084_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative084Code) :=
  oneOneThreeUpgradeRepresentative084.universal_of_fifteen
    ⟨![-3, 0, 0, 2],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative084Code)
            ![-3, 0, 0, 2]).symm.trans
        oneOneThreeUpgradeRepresentative084_fifteen_checked⟩

/-- Escalation code for representative 085. -/
def oneOneThreeUpgradeRepresentative085Code : OneOneThreeUpgradeCode :=
  (7, 7, 9)

/-- Finite witness vectors for representative 085. -/
def oneOneThreeUpgradeRepresentative085Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![-1, -1, 1, 1], ![0, 0, 0, 0], ![-1, 2, -2, 1], ![-2, 2, -1, 2], ![-1, 4, -2, 1],
    ![-2, -1, -4, 2], ![-1, 1, 4, 1], ![0, 4, 1, 2], ![-1, 1, -5, 1], ![-3, 1, -5, 2],
    ![-1, 5, 4, 1], ![0, 2, -5, 2], ![-1, 5, -5, 1], ![-2, 7, 2, 2], ![1, 7, 4, 1],
    ![-2, -2, -7, 2], ![0, 1, -7, 1], ![-2, 9, -2, 2], ![-1, 2, 7, 1], ![-2, 0, 7, 2],
    ![-1, -1, -8, 1], ![-1, 0, -8, 2], ![-1, 0, 8, 1]]

theorem oneOneThreeUpgradeRepresentative085_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative085Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative085_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative085Code
        oneOneThreeUpgradeRepresentative085Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 085. -/
def oneOneThreeUpgradeRepresentative085 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative085Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative085_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative085Witnesses
  checked := oneOneThreeUpgradeRepresentative085_checked

theorem oneOneThreeUpgradeRepresentative085_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative085Code)
        ![-3, -2, -2, 2] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative085_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative085Code) :=
  oneOneThreeUpgradeRepresentative085.universal_of_fifteen
    ⟨![-3, -2, -2, 2],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative085Code)
            ![-3, -2, -2, 2]).symm.trans
        oneOneThreeUpgradeRepresentative085_fifteen_checked⟩

/-- Escalation code for representative 086. -/
def oneOneThreeUpgradeRepresentative086Code : OneOneThreeUpgradeCode :=
  (7, 7, 10)

/-- Finite witness vectors for representative 086. -/
def oneOneThreeUpgradeRepresentative086Witnesses : Fin 19 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![-1, 1, 2, 1], ![-1, 4, -1, 1], ![-1, -1, -4, 1],
    ![0, 5, 1, 1], ![-1, 0, 4, 1], ![-1, 0, -5, 1], ![-1, 3, 4, 1], ![-1, -1, 5, 1],
    ![1, 7, 2, 1], ![1, 2, 5, 1], ![-1, 6, 4, 1], ![-1, 6, -5, 1], ![-1, 8, -4, 1],
    ![-1, 1, -7, 1], ![-1, 10, 2, 1], ![-1, 7, 5, 1], ![-1, 9, 4, 1]]

theorem oneOneThreeUpgradeRepresentative086_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative086Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative086_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative086Code
        oneOneThreeUpgradeRepresentative086Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 086. -/
def oneOneThreeUpgradeRepresentative086 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative086Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative086_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative086Witnesses
  checked := oneOneThreeUpgradeRepresentative086_checked

theorem oneOneThreeUpgradeRepresentative086_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative086Code)
        ![-1, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative086_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative086Code) :=
  oneOneThreeUpgradeRepresentative086.universal_of_fifteen
    ⟨![-1, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative086Code)
            ![-1, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative086_fifteen_checked⟩

/-- Escalation code for representative 087. -/
def oneOneThreeUpgradeRepresentative087Code : OneOneThreeUpgradeCode :=
  (7, 7, 11)

/-- Finite witness vectors for representative 087. -/
def oneOneThreeUpgradeRepresentative087Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative087_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative087Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative087_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative087Code
        oneOneThreeUpgradeRepresentative087Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 087. -/
def oneOneThreeUpgradeRepresentative087 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative087Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative087_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative087Witnesses
  checked := oneOneThreeUpgradeRepresentative087_checked

theorem oneOneThreeUpgradeRepresentative087_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative087Code)
        ![-3, -3, 1, 2] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative087_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative087Code) :=
  oneOneThreeUpgradeRepresentative087.universal_of_fifteen
    ⟨![-3, -3, 1, 2],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative087Code)
            ![-3, -3, 1, 2]).symm.trans
        oneOneThreeUpgradeRepresentative087_fifteen_checked⟩

/-- Escalation code for representative 088. -/
def oneOneThreeUpgradeRepresentative088Code : OneOneThreeUpgradeCode :=
  (7, 7, 12)

/-- Finite witness vectors for representative 088. -/
def oneOneThreeUpgradeRepresentative088Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![0, 0, 0, 0], ![-1, 0, 2, 1]]

theorem oneOneThreeUpgradeRepresentative088_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative088Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative088_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative088Code
        oneOneThreeUpgradeRepresentative088Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 088. -/
def oneOneThreeUpgradeRepresentative088 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative088Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative088_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative088Witnesses
  checked := oneOneThreeUpgradeRepresentative088_checked

theorem oneOneThreeUpgradeRepresentative088_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative088Code)
        ![-1, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative088_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative088Code) :=
  oneOneThreeUpgradeRepresentative088.universal_of_fifteen
    ⟨![-1, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative088Code)
            ![-1, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative088_fifteen_checked⟩

/-- Look up the coefficient code by its representative index. -/
def oneOneThreeUpgradeRepresentativeCodes : Fin 89 → OneOneThreeUpgradeCode :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneOneThreeUpgradeRepresentative000Code, oneOneThreeUpgradeRepresentative001Code,
          oneOneThreeUpgradeRepresentative002Code, oneOneThreeUpgradeRepresentative003Code,
          oneOneThreeUpgradeRepresentative004Code, oneOneThreeUpgradeRepresentative005Code,
          oneOneThreeUpgradeRepresentative006Code, oneOneThreeUpgradeRepresentative007Code,
          oneOneThreeUpgradeRepresentative008Code, oneOneThreeUpgradeRepresentative009Code,
          oneOneThreeUpgradeRepresentative010Code])
        (![oneOneThreeUpgradeRepresentative011Code, oneOneThreeUpgradeRepresentative012Code,
          oneOneThreeUpgradeRepresentative013Code, oneOneThreeUpgradeRepresentative014Code,
          oneOneThreeUpgradeRepresentative015Code, oneOneThreeUpgradeRepresentative016Code,
          oneOneThreeUpgradeRepresentative017Code, oneOneThreeUpgradeRepresentative018Code,
          oneOneThreeUpgradeRepresentative019Code, oneOneThreeUpgradeRepresentative020Code,
          oneOneThreeUpgradeRepresentative021Code]))
      (Fin.append
        (![oneOneThreeUpgradeRepresentative022Code, oneOneThreeUpgradeRepresentative023Code,
          oneOneThreeUpgradeRepresentative024Code, oneOneThreeUpgradeRepresentative025Code,
          oneOneThreeUpgradeRepresentative026Code, oneOneThreeUpgradeRepresentative027Code,
          oneOneThreeUpgradeRepresentative028Code, oneOneThreeUpgradeRepresentative029Code,
          oneOneThreeUpgradeRepresentative030Code, oneOneThreeUpgradeRepresentative031Code,
          oneOneThreeUpgradeRepresentative032Code])
        (![oneOneThreeUpgradeRepresentative033Code, oneOneThreeUpgradeRepresentative034Code,
          oneOneThreeUpgradeRepresentative035Code, oneOneThreeUpgradeRepresentative036Code,
          oneOneThreeUpgradeRepresentative037Code, oneOneThreeUpgradeRepresentative038Code,
          oneOneThreeUpgradeRepresentative039Code, oneOneThreeUpgradeRepresentative040Code,
          oneOneThreeUpgradeRepresentative041Code, oneOneThreeUpgradeRepresentative042Code,
          oneOneThreeUpgradeRepresentative043Code])))
    (Fin.append
      (Fin.append
        (![oneOneThreeUpgradeRepresentative044Code, oneOneThreeUpgradeRepresentative045Code,
          oneOneThreeUpgradeRepresentative046Code, oneOneThreeUpgradeRepresentative047Code,
          oneOneThreeUpgradeRepresentative048Code, oneOneThreeUpgradeRepresentative049Code,
          oneOneThreeUpgradeRepresentative050Code, oneOneThreeUpgradeRepresentative051Code,
          oneOneThreeUpgradeRepresentative052Code, oneOneThreeUpgradeRepresentative053Code,
          oneOneThreeUpgradeRepresentative054Code])
        (![oneOneThreeUpgradeRepresentative055Code, oneOneThreeUpgradeRepresentative056Code,
          oneOneThreeUpgradeRepresentative057Code, oneOneThreeUpgradeRepresentative058Code,
          oneOneThreeUpgradeRepresentative059Code, oneOneThreeUpgradeRepresentative060Code,
          oneOneThreeUpgradeRepresentative061Code, oneOneThreeUpgradeRepresentative062Code,
          oneOneThreeUpgradeRepresentative063Code, oneOneThreeUpgradeRepresentative064Code,
          oneOneThreeUpgradeRepresentative065Code]))
      (Fin.append
        (![oneOneThreeUpgradeRepresentative066Code, oneOneThreeUpgradeRepresentative067Code,
          oneOneThreeUpgradeRepresentative068Code, oneOneThreeUpgradeRepresentative069Code,
          oneOneThreeUpgradeRepresentative070Code, oneOneThreeUpgradeRepresentative071Code,
          oneOneThreeUpgradeRepresentative072Code, oneOneThreeUpgradeRepresentative073Code,
          oneOneThreeUpgradeRepresentative074Code, oneOneThreeUpgradeRepresentative075Code,
          oneOneThreeUpgradeRepresentative076Code])
        (![oneOneThreeUpgradeRepresentative077Code, oneOneThreeUpgradeRepresentative078Code,
          oneOneThreeUpgradeRepresentative079Code, oneOneThreeUpgradeRepresentative080Code,
          oneOneThreeUpgradeRepresentative081Code, oneOneThreeUpgradeRepresentative082Code,
          oneOneThreeUpgradeRepresentative083Code, oneOneThreeUpgradeRepresentative084Code,
          oneOneThreeUpgradeRepresentative085Code, oneOneThreeUpgradeRepresentative086Code,
          oneOneThreeUpgradeRepresentative087Code, oneOneThreeUpgradeRepresentative088Code])))

private theorem oneOneThreeUpgradeRepresentativeCasesLeft (i : Fin 44)
    {n : ℕ} (hn : 0 < n) (hs : Squarefree n) (hn15 : n ≠ 15) :
    Represents
      (oneOneThreeUpgradeForm (oneOneThreeUpgradeRepresentativeCodes (Fin.castAdd 45 i))) n := by
  fin_cases i
  · exact
      oneOneThreeUpgradeRepresentative000.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative001.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative002.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative003.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative004.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative005.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative006.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative007.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative008.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative009.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative010.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative011.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative012.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative013.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative014.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative015.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative016.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative017.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative018.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative019.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative020.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative021.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative022.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative023.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative024.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative025.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative026.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative027.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative028.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative029.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative030.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative031.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative032.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative033.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative034.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative035.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative036.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative037.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative038.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative039.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative040.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative041.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative042.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative043.represents_squarefree_of_ne_fifteen hn hs hn15

private theorem oneOneThreeUpgradeRepresentativeCasesRight (i : Fin 45)
    {n : ℕ} (hn : 0 < n) (hs : Squarefree n) (hn15 : n ≠ 15) :
    Represents
      (oneOneThreeUpgradeForm (oneOneThreeUpgradeRepresentativeCodes (Fin.natAdd 44 i))) n := by
  fin_cases i
  · exact
      oneOneThreeUpgradeRepresentative044.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative045.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative046.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative047.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative048.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative049.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative050.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative051.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative052.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative053.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative054.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative055.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative056.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative057.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative058.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative059.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative060.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative061.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative062.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative063.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative064.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative065.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative066.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative067.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative068.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative069.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative070.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative071.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative072.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative073.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative074.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative075.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative076.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative077.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative078.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative079.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative080.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative081.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative082.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative083.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative084.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative085.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative086.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative087.represents_squarefree_of_ne_fifteen hn hs hn15
  · exact
      oneOneThreeUpgradeRepresentative088.represents_squarefree_of_ne_fifteen hn hs hn15

theorem oneOneThreeUpgradeRepresentative_represents_squarefree_of_ne_fifteen (i : Fin 89)
    {n : ℕ} (hn : 0 < n) (hs : Squarefree n) (hn15 : n ≠ 15) :
    Represents (oneOneThreeUpgradeForm (oneOneThreeUpgradeRepresentativeCodes i)) n := by
  refine Fin.addCases (m := 44) (n := 45) ?_ ?_ i
  · intro index
    exact oneOneThreeUpgradeRepresentativeCasesLeft index hn hs hn15
  · intro index
    exact oneOneThreeUpgradeRepresentativeCasesRight index hn hs hn15

/-- The one one three upgrade signed permutations data used in the quadratic-form certificates. -/
def oneOneThreeUpgradeSignedPermutations : Fin 16 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]]

/-- The one one three upgrade lookup 00 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At00 k).1))
            (oneOneThreeUpgradeMatrix (0, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 00 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At01 k).1))
            (oneOneThreeUpgradeMatrix (0, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 00 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (83, 15), (82, 15), (81, 15), (80, 14),
    (81, 14), (82, 14), (83, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At02 k).1))
            (oneOneThreeUpgradeMatrix (0, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 00 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 15), (65, 15), (64, 15), (63, 15), (62, 14),
    (63, 14), (64, 14), (65, 14), (66, 14), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At03 k).1))
            (oneOneThreeUpgradeMatrix (0, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 00 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (37, 13), (36, 13), (35, 13), (34, 13), (33, 12),
    (34, 12), (35, 12), (36, 12), (37, 12), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At04 k).1))
            (oneOneThreeUpgradeMatrix (0, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 00 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 13), (65, 13), (64, 13), (63, 13), (62, 12),
    (63, 12), (64, 12), (65, 12), (66, 12), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At05 k).1))
            (oneOneThreeUpgradeMatrix (0, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 00 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (83, 13), (82, 13), (81, 13), (80, 12),
    (81, 12), (82, 12), (83, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At06 k).1))
            (oneOneThreeUpgradeMatrix (0, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 00 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At07 k).1))
            (oneOneThreeUpgradeMatrix (0, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 00 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup00At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup00At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup00At08 k).1))
            (oneOneThreeUpgradeMatrix (0, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At00 k).1))
            (oneOneThreeUpgradeMatrix (1, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (88, 7), (87, 7), (86, 7), (85, 7), (84, 6), (85, 6),
    (86, 6), (87, 6), (88, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At01 k).1))
            (oneOneThreeUpgradeMatrix (1, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (79, 15), (78, 15), (77, 15), (76, 15), (75, 15), (74, 14),
    (75, 14), (76, 14), (77, 14), (78, 14), (79, 14), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At02 k).1))
            (oneOneThreeUpgradeMatrix (1, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (61, 15), (60, 15), (59, 15), (58, 15), (57, 15), (56, 15), (55, 14),
    (56, 14), (57, 14), (58, 14), (59, 14), (60, 14), (61, 14), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At03 k).1))
            (oneOneThreeUpgradeMatrix (1, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (32, 13), (31, 13), (30, 13), (29, 13), (28, 13), (27, 13), (26, 12),
    (27, 12), (28, 12), (29, 12), (30, 12), (31, 12), (32, 12), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At04_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At04 k).1))
            (oneOneThreeUpgradeMatrix (1, 4, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 05 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At05 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (61, 13), (60, 13), (59, 13), (58, 13), (57, 13), (56, 13), (55, 12),
    (56, 12), (57, 12), (58, 12), (59, 12), (60, 12), (61, 12), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At05_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At05 k).1))
            (oneOneThreeUpgradeMatrix (1, 5, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 06 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At06 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (79, 13), (78, 13), (77, 13), (76, 13), (75, 13), (74, 12),
    (75, 12), (76, 12), (77, 12), (78, 12), (79, 12), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At06_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At06 k).1))
            (oneOneThreeUpgradeMatrix (1, 6, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 07 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At07 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (88, 5), (87, 5), (86, 5), (85, 5), (84, 4), (85, 4),
    (86, 4), (87, 4), (88, 4), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At07_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At07 k).1))
            (oneOneThreeUpgradeMatrix (1, 7, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 01 08 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup01At08 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup01At08_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup01At08 k).1))
            (oneOneThreeUpgradeMatrix (1, 8, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 00 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At00 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (83, 7), (82, 7), (81, 7), (80, 6), (81, 6),
    (82, 6), (83, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup02At00_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At00 k).1))
            (oneOneThreeUpgradeMatrix (2, 0, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 01 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At01 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (79, 7), (78, 7), (77, 7), (76, 7), (75, 7), (74, 6), (75, 6),
    (76, 6), (77, 6), (78, 6), (79, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup02At01_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At01 k).1))
            (oneOneThreeUpgradeMatrix (2, 1, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 02 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At02 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (0, 0), (73, 7), (72, 7), (71, 7), (70, 7), (69, 7), (68, 7), (67, 6),
    (68, 6), (69, 6), (70, 6), (71, 6), (72, 6), (73, 6), (0, 0), (0, 0)]

theorem oneOneThreeUpgradeLookup02At02_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At02 k).1))
            (oneOneThreeUpgradeMatrix (2, 2, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 03 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At03 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (54, 15), (53, 15), (52, 15), (51, 15), (50, 15), (49, 15), (48, 15),
    (47, 14), (48, 14), (49, 14), (50, 14), (51, 14), (52, 14), (53, 14), (54, 14),
    (0, 0)]

theorem oneOneThreeUpgradeLookup02At03_checked :
    ∀ k : Fin 17,
      OneOneThreeUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeUpgradeMatrix
              (oneOneThreeUpgradeRepresentativeCodes (oneOneThreeUpgradeLookup02At03 k).1))
            (oneOneThreeUpgradeMatrix (2, 3, k))
            (oneOneThreeUpgradeSignedPermutations (oneOneThreeUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three upgrade lookup 02 04 table for finite certificate replay. -/
def oneOneThreeUpgradeLookup02At04 : Fin 17 → (Fin 89 × Fin 16) :=
  ![(0, 0), (25, 13), (24, 13), (23, 13), (22, 13), (21, 13), (20, 13), (19, 13),
    (18, 12), (19, 12), (20, 12), (21, 12), (22, 12), (23, 12), (24, 12), (25, 12),
    (0, 0)]

end Freely290
