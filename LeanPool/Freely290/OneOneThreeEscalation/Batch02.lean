/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeEscalation.Batch01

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

theorem oneOneThreeUpgradeRepresentative021_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative021Code) :=
  oneOneThreeUpgradeRepresentative021.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative021Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative021_fifteen_checked⟩

/-- Escalation code for representative 022. -/
def oneOneThreeUpgradeRepresentative022Code : OneOneThreeUpgradeCode :=
  (4, 6, 12)

/-- Finite witness vectors for representative 022. -/
def oneOneThreeUpgradeRepresentative022Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, -3, 1], ![2, 1, 2, 1], ![1, 1, -4, 1],
    ![1, 4, 2, 1], ![0, -1, -5, 1], ![0, -1, 4, 1], ![0, 2, 4, 1], ![1, 6, -4, 1],
    ![0, 5, -5, 1], ![0, 3, -6, 1], ![0, 4, -6, 1], ![3, 4, -6, 1], ![2, 1, -7, 1]]

theorem oneOneThreeUpgradeRepresentative022_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative022Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative022_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative022Code
        oneOneThreeUpgradeRepresentative022Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 022. -/
def oneOneThreeUpgradeRepresentative022 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative022Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative022_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative022Witnesses
  checked := oneOneThreeUpgradeRepresentative022_checked

theorem oneOneThreeUpgradeRepresentative022_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative022Code)
        ![1, 2, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative022_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative022Code) :=
  oneOneThreeUpgradeRepresentative022.universal_of_fifteen
    ⟨![1, 2, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative022Code)
            ![1, 2, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative022_fifteen_checked⟩

/-- Escalation code for representative 023. -/
def oneOneThreeUpgradeRepresentative023Code : OneOneThreeUpgradeCode :=
  (4, 6, 13)

/-- Finite witness vectors for representative 023. -/
def oneOneThreeUpgradeRepresentative023Witnesses : Fin 47 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![1, 3, -2, 1], ![0, -1, -4, 1], ![0, 2, -4, 1],
    ![0, 1, 3, 1], ![1, 1, -5, 1], ![0, 5, -4, 1], ![1, 1, 4, 1], ![0, 1, -6, 1],
    ![0, 6, 3, 1], ![0, -1, 5, 1], ![0, 2, 5, 1], ![1, 6, 4, 1], ![0, 6, -6, 1],
    ![0, 5, 5, 1], ![1, 11, 0, 1], ![0, 3, 6, 1], ![0, 4, 6, 1], ![0, 11, -4, 1],
    ![0, 8, 5, 1], ![1, 10, 4, 1], ![0, 0, -9, 1], ![0, 13, -3, 1], ![1, 7, -8, 1],
    ![1, 14, 0, 1], ![1, 5, -9, 1], ![0, 11, 5, 1], ![0, 14, -4, 1], ![0, 7, -9, 1],
    ![2, 14, 3, 1], ![1, 8, -9, 1], ![0, 0, 9, 1], ![0, 9, -9, 1], ![0, 12, 6, 1],
    ![2, 1, -11, 1], ![0, 14, 5, 1], ![0, 13, 6, 1], ![1, 11, -9, 1], ![0, 7, 9, 1],
    ![0, 18, 0, 1], ![1, 8, 9, 1], ![1, 13, 7, 1], ![0, 3, -12, 1], ![0, 4, -12, 1],
    ![2, 17, -6, 1], ![1, 7, 10, 1]]

theorem oneOneThreeUpgradeRepresentative023_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative023Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative023_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative023Code
        oneOneThreeUpgradeRepresentative023Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 023. -/
def oneOneThreeUpgradeRepresentative023 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative023Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative023_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative023Witnesses
  checked := oneOneThreeUpgradeRepresentative023_checked

theorem oneOneThreeUpgradeRepresentative023_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative023Code)
        ![1, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative023_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative023Code) :=
  oneOneThreeUpgradeRepresentative023.universal_of_fifteen
    ⟨![1, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative023Code)
            ![1, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative023_fifteen_checked⟩

/-- Escalation code for representative 024. -/
def oneOneThreeUpgradeRepresentative024Code : OneOneThreeUpgradeCode :=
  (4, 6, 14)

/-- Finite witness vectors for representative 024. -/
def oneOneThreeUpgradeRepresentative024Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, -2, 1]]

theorem oneOneThreeUpgradeRepresentative024_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative024Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative024_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative024Code
        oneOneThreeUpgradeRepresentative024Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 024. -/
def oneOneThreeUpgradeRepresentative024 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative024Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative024_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative024Witnesses
  checked := oneOneThreeUpgradeRepresentative024_checked

theorem oneOneThreeUpgradeRepresentative024_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative024Code)
        ![0, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative024_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative024Code) :=
  oneOneThreeUpgradeRepresentative024.universal_of_fifteen
    ⟨![0, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative024Code)
            ![0, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative024_fifteen_checked⟩

/-- Escalation code for representative 025. -/
def oneOneThreeUpgradeRepresentative025Code : OneOneThreeUpgradeCode :=
  (4, 6, 15)

/-- Finite witness vectors for representative 025. -/
def oneOneThreeUpgradeRepresentative025Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, 1, 1], ![1, 0, 2, 1], ![1, 3, -4, 1],
    ![0, 5, 1, 1], ![0, 6, -3, 1], ![0, 3, 3, 1], ![0, 4, 3, 1], ![0, 3, -6, 1],
    ![0, 4, -6, 1], ![0, 9, 0, 1], ![3, 9, 0, 1], ![1, 10, -1, 1], ![0, 10, -3, 1]]

theorem oneOneThreeUpgradeRepresentative025_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative025Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative025_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative025Code
        oneOneThreeUpgradeRepresentative025Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 025. -/
def oneOneThreeUpgradeRepresentative025 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative025Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative025_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative025Witnesses
  checked := oneOneThreeUpgradeRepresentative025_checked

theorem oneOneThreeUpgradeRepresentative025_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative025Code)
        ![0, -1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative025_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative025Code) :=
  oneOneThreeUpgradeRepresentative025.universal_of_fifteen
    ⟨![0, -1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative025Code)
            ![0, -1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative025_fifteen_checked⟩

/-- Escalation code for representative 026. -/
def oneOneThreeUpgradeRepresentative026Code : OneOneThreeUpgradeCode :=
  (4, 7, 8)

/-- Finite witness vectors for representative 026. -/
def oneOneThreeUpgradeRepresentative026Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 3, 0, 1], ![0, 0, 3, 1], ![3, 0, 3, 1],
    ![0, 3, 3, 1], ![0, 6, 0, 1]]

theorem oneOneThreeUpgradeRepresentative026_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative026Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative026_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative026Code
        oneOneThreeUpgradeRepresentative026Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 026. -/
def oneOneThreeUpgradeRepresentative026 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative026Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative026_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative026Witnesses
  checked := oneOneThreeUpgradeRepresentative026_checked

theorem oneOneThreeUpgradeRepresentative026_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative026Code)
        ![3, 0, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative026_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative026Code) :=
  oneOneThreeUpgradeRepresentative026.universal_of_fifteen
    ⟨![3, 0, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative026Code)
            ![3, 0, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative026_fifteen_checked⟩

/-- Escalation code for representative 027. -/
def oneOneThreeUpgradeRepresentative027Code : OneOneThreeUpgradeCode :=
  (4, 7, 9)

/-- Finite witness vectors for representative 027. -/
def oneOneThreeUpgradeRepresentative027Witnesses : Fin 59 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1], ![0, 0, 0, 0], ![0, 1, 2, 1], ![3, 1, 2, 1], ![2, 3, 2, 1],
    ![1, 0, -4, 1], ![0, 2, -4, 1], ![1, 2, 4, 1], ![0, 4, -4, 1], ![1, 0, 5, 1],
    ![0, 2, 5, 1], ![1, 3, 5, 1], ![0, 4, 5, 1], ![3, 4, 5, 1], ![2, 7, 4, 1],
    ![1, 6, 5, 1], ![0, 1, -7, 1], ![1, -1, 7, 1], ![2, 1, 7, 1], ![7, 7, 4, 1],
    ![0, 5, -7, 1], ![1, 1, -8, 1], ![0, -1, 8, 1], ![1, 11, 4, 1], ![2, 4, -8, 1],
    ![1, 5, -8, 1], ![0, 0, -9, 1], ![1, 8, 7, 1], ![0, 0, 9, 1], ![1, 12, 5, 1],
    ![0, 3, 9, 1], ![1, 13, -5, 1], ![0, -1, -10, 1], ![3, -1, -10, 1], ![0, 6, 9, 1],
    ![1, 1, 10, 1], ![2, 2, 10, 1], ![5, -1, 10, 1], ![0, 9, -9, 1], ![1, -1, -11, 1],
    ![0, 7, -10, 1], ![3, 7, -10, 1], ![0, 1, 11, 1], ![3, 1, 11, 1], ![2, 3, 11, 1],
    ![5, 4, -11, 1], ![0, 5, 11, 1], ![1, 7, -11, 1], ![0, 12, 9, 1], ![1, 8, -11, 1],
    ![6, 5, 11, 1], ![1, 16, 7, 1], ![2, 11, 10, 1], ![7, 6, 11, 1], ![2, 9, 11, 1],
    ![1, 0, -13, 1], ![0, 2, -13, 1], ![1, 3, -13, 1], ![0, 4, -13, 1]]

theorem oneOneThreeUpgradeRepresentative027_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative027Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative027_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative027Code
        oneOneThreeUpgradeRepresentative027Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 027. -/
def oneOneThreeUpgradeRepresentative027 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative027Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative027_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative027Witnesses
  checked := oneOneThreeUpgradeRepresentative027_checked

theorem oneOneThreeUpgradeRepresentative027_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative027Code)
        ![1, -1, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative027_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative027Code) :=
  oneOneThreeUpgradeRepresentative027.universal_of_fifteen
    ⟨![1, -1, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative027Code)
            ![1, -1, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative027_fifteen_checked⟩

/-- Escalation code for representative 028. -/
def oneOneThreeUpgradeRepresentative028Code : OneOneThreeUpgradeCode :=
  (4, 7, 10)

/-- Finite witness vectors for representative 028. -/
def oneOneThreeUpgradeRepresentative028Witnesses : Fin 55 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, -2, 1], ![1, 2, 2, 1], ![0, 4, -2, 1],
    ![0, 5, 1, 1], ![0, -1, 4, 1], ![0, -1, -5, 1], ![1, 7, -1, 1], ![1, 5, -4, 1],
    ![1, 1, 5, 1], ![2, 2, 5, 1], ![0, 9, 0, 1], ![1, 9, -2, 1], ![0, 7, 4, 1],
    ![0, 7, -5, 1], ![0, 8, 4, 1], ![0, 8, -5, 1], ![0, 11, -2, 1], ![0, 2, 7, 1],
    ![0, 1, -8, 1], ![0, 4, 7, 1], ![2, 3, -8, 1], ![1, -1, 8, 1], ![0, 5, -8, 1],
    ![0, 0, -9, 1], ![2, 6, -8, 1], ![0, 3, -9, 1], ![2, 5, 8, 1], ![0, 0, 9, 1],
    ![0, 15, 0, 1], ![0, 3, 9, 1], ![1, 11, -7, 1], ![1, 8, 8, 1], ![0, 10, -8, 1],
    ![0, 6, 9, 1], ![0, 1, 10, 1], ![0, 9, -9, 1], ![1, 0, -11, 1], ![0, 2, -11, 1],
    ![0, 5, 10, 1], ![0, 4, -11, 1], ![0, 18, 0, 1], ![1, 18, -2, 1], ![0, 17, 4, 1],
    ![0, 12, -9, 1], ![0, 14, -8, 1], ![0, 19, 1, 1], ![1, 15, 7, 1], ![0, 12, 9, 1],
    ![0, 10, 10, 1], ![1, 19, -4, 1], ![0, 20, -2, 1], ![1, 20, 2, 1], ![1, 1, -13, 1]]

theorem oneOneThreeUpgradeRepresentative028_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative028Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative028_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative028Code
        oneOneThreeUpgradeRepresentative028Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 028. -/
def oneOneThreeUpgradeRepresentative028 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative028Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative028_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative028Witnesses
  checked := oneOneThreeUpgradeRepresentative028_checked

theorem oneOneThreeUpgradeRepresentative028_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative028Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative028_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative028Code) :=
  oneOneThreeUpgradeRepresentative028.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative028Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative028_fifteen_checked⟩

/-- Escalation code for representative 029. -/
def oneOneThreeUpgradeRepresentative029Code : OneOneThreeUpgradeCode :=
  (4, 7, 11)

/-- Finite witness vectors for representative 029. -/
def oneOneThreeUpgradeRepresentative029Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![3, 0, -3, 1], ![0, 0, -4, 1],
    ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative029_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative029Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative029_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative029Code
        oneOneThreeUpgradeRepresentative029Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 029. -/
def oneOneThreeUpgradeRepresentative029 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative029Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative029_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative029Witnesses
  checked := oneOneThreeUpgradeRepresentative029_checked

theorem oneOneThreeUpgradeRepresentative029_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative029Code)
        ![3, 0, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative029_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative029Code) :=
  oneOneThreeUpgradeRepresentative029.universal_of_fifteen
    ⟨![3, 0, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative029Code)
            ![3, 0, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative029_fifteen_checked⟩

/-- Escalation code for representative 030. -/
def oneOneThreeUpgradeRepresentative030Code : OneOneThreeUpgradeCode :=
  (4, 7, 12)

/-- Finite witness vectors for representative 030. -/
def oneOneThreeUpgradeRepresentative030Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, 2, 1], ![0, 4, -1, 1], ![0, 1, -4, 1],
    ![1, 5, -2, 1], ![0, 6, 0, 1], ![1, -1, 4, 1], ![0, 5, -4, 1], ![2, 7, 1, 1],
    ![0, 7, 2, 1], ![0, 1, 5, 1], ![0, 8, 2, 1], ![0, -1, -7, 1], ![1, 7, -5, 1],
    ![0, 5, 5, 1], ![1, 8, -5, 1], ![0, 11, -1, 1], ![0, 10, -4, 1], ![1, 2, -8, 1],
    ![0, 12, 0, 1], ![0, 7, -7, 1], ![2, 10, 4, 1], ![0, 0, -9, 1], ![1, 5, 7, 1],
    ![0, 3, -9, 1], ![0, 2, 8, 1], ![1, 3, 8, 1], ![0, 4, 8, 1], ![0, 6, -9, 1],
    ![0, 2, -10, 1], ![0, 0, 9, 1], ![0, 4, -10, 1], ![0, 3, 9, 1], ![1, 10, 7, 1],
    ![0, 9, -9, 1], ![0, 16, 2, 1], ![0, 6, 9, 1], ![2, -1, 10, 1]]

theorem oneOneThreeUpgradeRepresentative030_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative030Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative030_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative030Code
        oneOneThreeUpgradeRepresentative030Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 030. -/
def oneOneThreeUpgradeRepresentative030 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative030Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative030_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative030Witnesses
  checked := oneOneThreeUpgradeRepresentative030_checked

theorem oneOneThreeUpgradeRepresentative030_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative030Code)
        ![0, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative030_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative030Code) :=
  oneOneThreeUpgradeRepresentative030.universal_of_fifteen
    ⟨![0, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative030Code)
            ![0, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative030_fifteen_checked⟩

/-- Escalation code for representative 031. -/
def oneOneThreeUpgradeRepresentative031Code : OneOneThreeUpgradeCode :=
  (4, 7, 13)

/-- Finite witness vectors for representative 031. -/
def oneOneThreeUpgradeRepresentative031Witnesses : Fin 27 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![0, 0, 0, 0], ![0, 2, 1, 1], ![1, -1, -4, 1], ![0, 4, 1, 1],
    ![3, 4, 1, 1], ![0, 1, -5, 1], ![1, 5, 2, 1], ![0, 1, 4, 1], ![3, 1, 4, 1],
    ![0, 5, -5, 1], ![1, -1, 5, 1], ![0, 5, 4, 1], ![1, 1, -7, 1], ![2, 2, -7, 1],
    ![5, -1, -7, 1], ![2, 4, -7, 1], ![1, 0, -8, 1], ![0, 2, -8, 1], ![1, 3, -8, 1],
    ![0, -1, 7, 1], ![1, 8, 5, 1], ![0, 0, -9, 1], ![1, 6, -8, 1], ![0, 3, -9, 1],
    ![3, 3, -9, 1], ![2, -1, 8, 1]]

theorem oneOneThreeUpgradeRepresentative031_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative031Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative031_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative031Code
        oneOneThreeUpgradeRepresentative031Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 031. -/
def oneOneThreeUpgradeRepresentative031 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative031Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative031_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative031Witnesses
  checked := oneOneThreeUpgradeRepresentative031_checked

theorem oneOneThreeUpgradeRepresentative031_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative031Code)
        ![1, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative031_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative031Code) :=
  oneOneThreeUpgradeRepresentative031.universal_of_fifteen
    ⟨![1, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative031Code)
            ![1, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative031_fifteen_checked⟩

/-- Escalation code for representative 032. -/
def oneOneThreeUpgradeRepresentative032Code : OneOneThreeUpgradeCode :=
  (4, 7, 14)

/-- Finite witness vectors for representative 032. -/
def oneOneThreeUpgradeRepresentative032Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, -2, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative032_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative032Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative032_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative032Code
        oneOneThreeUpgradeRepresentative032Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 032. -/
def oneOneThreeUpgradeRepresentative032 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative032Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative032_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative032Witnesses
  checked := oneOneThreeUpgradeRepresentative032_checked

theorem oneOneThreeUpgradeRepresentative032_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative032Code)
        ![0, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative032_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative032Code) :=
  oneOneThreeUpgradeRepresentative032.universal_of_fifteen
    ⟨![0, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative032Code)
            ![0, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative032_fifteen_checked⟩

/-- Escalation code for representative 033. -/
def oneOneThreeUpgradeRepresentative033Code : OneOneThreeUpgradeCode :=
  (4, 8, 8)

/-- Finite witness vectors for representative 033. -/
def oneOneThreeUpgradeRepresentative033Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1]]

theorem oneOneThreeUpgradeRepresentative033_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative033Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative033_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative033Code
        oneOneThreeUpgradeRepresentative033Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 033. -/
def oneOneThreeUpgradeRepresentative033 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative033Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative033_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative033Witnesses
  checked := oneOneThreeUpgradeRepresentative033_checked

theorem oneOneThreeUpgradeRepresentative033_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative033Code)
        ![0, -1, 2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative033_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative033Code) :=
  oneOneThreeUpgradeRepresentative033.universal_of_fifteen
    ⟨![0, -1, 2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative033Code)
            ![0, -1, 2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative033_fifteen_checked⟩

/-- Escalation code for representative 034. -/
def oneOneThreeUpgradeRepresentative034Code : OneOneThreeUpgradeCode :=
  (4, 8, 9)

/-- Finite witness vectors for representative 034. -/
def oneOneThreeUpgradeRepresentative034Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![0, -2, 1, 1], ![0, 0, 0, 0], ![2, 0, 2, 1], ![0, -1, 3, 1], ![0, 2, -3, 1],
    ![0, 3, -3, 1], ![3, 3, -3, 1], ![1, 4, 3, 1], ![4, 2, -4, 1], ![0, 7, 1, 1],
    ![0, 6, 3, 1], ![0, -1, -6, 1], ![1, 1, -6, 1], ![0, 9, 0, 1], ![0, 2, 6, 1],
    ![0, 3, 6, 1], ![0, 10, 1, 1], ![1, 2, -7, 1], ![0, 6, -6, 1], ![1, 10, 3, 1],
    ![0, -2, -8, 1], ![0, 1, -8, 1], ![0, 8, -6, 1], ![1, 12, 2, 1], ![0, 4, -8, 1],
    ![0, 13, 1, 1], ![0, 0, -9, 1], ![1, 10, -6, 1], ![0, 0, 9, 1], ![0, 7, -8, 1],
    ![2, 4, -9, 1]]

theorem oneOneThreeUpgradeRepresentative034_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative034Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative034_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative034Code
        oneOneThreeUpgradeRepresentative034Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 034. -/
def oneOneThreeUpgradeRepresentative034 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative034Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative034_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative034Witnesses
  checked := oneOneThreeUpgradeRepresentative034_checked

theorem oneOneThreeUpgradeRepresentative034_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative034Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative034_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative034Code) :=
  oneOneThreeUpgradeRepresentative034.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative034Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative034_fifteen_checked⟩

/-- Escalation code for representative 035. -/
def oneOneThreeUpgradeRepresentative035Code : OneOneThreeUpgradeCode :=
  (4, 8, 10)

/-- Finite witness vectors for representative 035. -/
def oneOneThreeUpgradeRepresentative035Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, -3, 1], ![1, 1, -3, 1], ![0, -2, -4, 1],
    ![0, 1, -4, 1], ![0, 3, 3, 1]]

theorem oneOneThreeUpgradeRepresentative035_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative035Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative035_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative035Code
        oneOneThreeUpgradeRepresentative035Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 035. -/
def oneOneThreeUpgradeRepresentative035 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative035Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative035_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative035Witnesses
  checked := oneOneThreeUpgradeRepresentative035_checked

theorem oneOneThreeUpgradeRepresentative035_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative035Code)
        ![1, 0, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative035_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative035Code) :=
  oneOneThreeUpgradeRepresentative035.universal_of_fifteen
    ⟨![1, 0, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative035Code)
            ![1, 0, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative035_fifteen_checked⟩

/-- Escalation code for representative 036. -/
def oneOneThreeUpgradeRepresentative036Code : OneOneThreeUpgradeCode :=
  (4, 8, 11)

/-- Finite witness vectors for representative 036. -/
def oneOneThreeUpgradeRepresentative036Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative036_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative036Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative036_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative036Code
        oneOneThreeUpgradeRepresentative036Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 036. -/
def oneOneThreeUpgradeRepresentative036 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative036Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative036_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative036Witnesses
  checked := oneOneThreeUpgradeRepresentative036_checked

theorem oneOneThreeUpgradeRepresentative036_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative036Code)
        ![2, 1, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative036_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative036Code) :=
  oneOneThreeUpgradeRepresentative036.universal_of_fifteen
    ⟨![2, 1, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative036Code)
            ![2, 1, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative036_fifteen_checked⟩

/-- Escalation code for representative 037. -/
def oneOneThreeUpgradeRepresentative037Code : OneOneThreeUpgradeCode :=
  (4, 8, 12)

/-- Finite witness vectors for representative 037. -/
def oneOneThreeUpgradeRepresentative037Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, -2, -2, 1], ![0, 0, 0, 0], ![1, -1, 2, 1]]

theorem oneOneThreeUpgradeRepresentative037_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative037Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative037_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative037Code
        oneOneThreeUpgradeRepresentative037Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 037. -/
def oneOneThreeUpgradeRepresentative037 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative037Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative037_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative037Witnesses
  checked := oneOneThreeUpgradeRepresentative037_checked

theorem oneOneThreeUpgradeRepresentative037_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative037Code)
        ![0, 1, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative037_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative037Code) :=
  oneOneThreeUpgradeRepresentative037.universal_of_fifteen
    ⟨![0, 1, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative037Code)
            ![0, 1, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative037_fifteen_checked⟩

/-- Escalation code for representative 038. -/
def oneOneThreeUpgradeRepresentative038Code : OneOneThreeUpgradeCode :=
  (5, 5, 8)

/-- Finite witness vectors for representative 038. -/
def oneOneThreeUpgradeRepresentative038Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, 2, 1], ![0, 0, 3, 1], ![2, 5, 0, 1],
    ![0, 6, -1, 1], ![0, 2, 4, 1], ![2, 5, 3, 1], ![0, 8, 0, 1], ![0, 2, -5, 1]]

theorem oneOneThreeUpgradeRepresentative038_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative038Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative038_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative038Code
        oneOneThreeUpgradeRepresentative038Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 038. -/
def oneOneThreeUpgradeRepresentative038 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative038Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative038_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative038Witnesses
  checked := oneOneThreeUpgradeRepresentative038_checked

theorem oneOneThreeUpgradeRepresentative038_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative038Code)
        ![0, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative038_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative038Code) :=
  oneOneThreeUpgradeRepresentative038.universal_of_fifteen
    ⟨![0, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative038Code)
            ![0, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative038_fifteen_checked⟩

/-- Escalation code for representative 039. -/
def oneOneThreeUpgradeRepresentative039Code : OneOneThreeUpgradeCode :=
  (5, 5, 9)

/-- Finite witness vectors for representative 039. -/
def oneOneThreeUpgradeRepresentative039Witnesses : Fin 87 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 1], ![0, 0, 0, 0], ![1, 1, 2, 1], ![0, 2, -1, 2], ![0, 2, 3, 1],
          ![1, 1, -3, 2], ![0, 1, 4, 1], ![0, 4, -3, 2], ![0, 1, -5, 1], ![-1, -1, -5, 2]])
        (![![0, 4, -5, 1], ![0, 6, 3, 2], ![0, 2, -6, 1], ![-1, 3, 5, 2], ![0, 3, 6, 1],
          ![2, 4, 5, 2], ![0, 5, 6, 1], ![-1, 1, -7, 2], ![0, 10, 4, 1], ![0, 10, 3, 2],
          ![0, 10, -5, 1]]))
      (Fin.append
        (![![1, 5, -7, 2], ![1, 3, -8, 1], ![0, 12, -3, 2], ![1, 5, -8, 1], ![-1, 0, 8, 2],
          ![0, 0, -9, 1], ![0, 0, -9, 2], ![0, 0, 9, 1], ![0, 5, 8, 2], ![0, 12, 6, 1],
          ![0, 0, 9, 2]])
        (![![1, 11, 7, 1], ![-1, 0, -10, 2], ![0, 8, -9, 1], ![2, 14, -5, 2], ![0, 8, 9, 1],
          ![0, 5, -10, 2], ![0, 9, 9, 1], ![4, 6, 9, 2], ![1, 2, -11, 1], ![0, 11, 8, 2],
          ![1, 1, 11, 1]])))
    (Fin.append
      (Fin.append
        (![![2, 18, -1, 2], ![1, 4, 11, 1], ![-1, 1, 11, 2], ![1, 16, -7, 1], ![4, 10, 9, 2],
          ![0, 3, -12, 1], ![0, 3, -12, 2], ![0, 2, 12, 1], ![0, 20, -1, 2], ![1, 12, 10, 1],
          ![0, 1, 12, 2]])
        (![![0, 6, 12, 1], ![6, 12, 9, 2], ![3, 8, -12, 1], ![-1, 3, -13, 2], ![0, 1, 13, 1],
          ![0, 16, -9, 2], ![0, 4, 13, 1], ![-1, -1, 13, 2], ![0, 17, 9, 1], ![0, 16, 9, 2],
          ![0, 1, -14, 1]]))
      (Fin.append
        (![![-1, 2, -14, 2], ![0, 4, -14, 1], ![0, 18, -9, 2], ![1, 9, 13, 1], ![0, 13, -12, 2],
          ![0, 7, -14, 1], ![0, 18, 9, 2], ![1, 8, -14, 1], ![-1, 4, 14, 2], ![0, 2, -15, 1],
          ![0, 24, 3, 2]])
        (![![0, 10, -14, 1], ![-1, 11, 13, 2], ![0, 3, 15, 1], ![0, 6, -15, 2], ![0, 5, 15, 1],
          ![0, 15, 12, 2], ![1, 23, -8, 1], ![0, 4, 15, 2], ![0, 13, -14, 1], ![1, 2, -16, 2],
          ![1, 4, -16, 1]])))

theorem oneOneThreeUpgradeRepresentative039_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative039Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative039_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative039Code
        oneOneThreeUpgradeRepresentative039Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 039. -/
def oneOneThreeUpgradeRepresentative039 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative039Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative039_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative039Witnesses
  checked := oneOneThreeUpgradeRepresentative039_checked

/-- Escalation code for representative 040. -/
def oneOneThreeUpgradeRepresentative040Code : OneOneThreeUpgradeCode :=
  (5, 5, 10)

/-- Finite witness vectors for representative 040. -/
def oneOneThreeUpgradeRepresentative040Witnesses : Fin 83 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, 2, 1], ![0, 2, -3, 1], ![0, 4, 2, 1],
        ![0, 3, 3, 1], ![1, 3, -4, 1], ![0, 5, 3, 1], ![0, 7, 2, 1], ![2, 6, 3, 1], ![0, 9, 0, 1],
        ![1, 3, 5, 1], ![0, 3, -6, 1], ![1, 5, 5, 1], ![0, 2, 6, 1], ![0, 1, -7, 1],
        ![2, 6, -6, 1], ![0, 4, -7, 1], ![0, 6, 6, 1], ![2, 11, 3, 1]])
      (Fin.append
        (![![1, 1, -8, 1], ![0, 7, -7, 1], ![0, 13, 2, 1], ![1, 8, -7, 1], ![1, 2, 8, 1],
          ![0, 0, -9, 1], ![1, 7, -8, 1], ![0, 10, -7, 1], ![0, 11, 6, 1], ![0, 0, 9, 1]])
        (![![2, 7, 8, 1], ![1, 16, 1, 1], ![0, 16, 2, 1], ![0, 8, -9, 1], ![0, 14, -6, 1],
          ![0, 9, -9, 1], ![1, 1, 10, 1], ![0, 8, 9, 1], ![0, 18, 0, 1], ![0, 9, 9, 1],
          ![0, 15, 6, 1]])))
    (Fin.append
      (Fin.append
        (![![2, 18, -3, 1], ![1, 7, 10, 1], ![0, 1, 11, 1], ![0, 19, 2, 1], ![0, 4, 11, 1],
          ![0, 2, -12, 1], ![1, 20, -1, 1], ![1, 10, 10, 1], ![0, 7, 11, 1], ![0, 6, -12, 1]])
        (![![1, 8, 11, 1], ![0, 3, 12, 1], ![1, 9, 11, 1], ![0, 5, 12, 1], ![0, 10, 11, 1],
          ![1, 13, 10, 1], ![0, 19, -7, 1], ![0, 22, 2, 1], ![0, 17, -9, 1], ![0, 11, -12, 1],
          ![1, 21, 5, 1]]))
      (Fin.append
        (![![0, 21, -6, 1], ![0, 13, 11, 1], ![3, 12, -12, 1], ![0, 23, 3, 1], ![1, 16, 10, 1],
          ![0, 18, 9, 1], ![0, 12, 12, 1], ![0, 24, -3, 1], ![1, 3, 14, 1], ![0, 22, -7, 1]])
        (![![0, 15, -12, 1], ![0, 3, -15, 1], ![0, 14, 12, 1], ![0, 5, -15, 1], ![1, 22, -8, 1],
          ![1, 14, -13, 1], ![0, 26, 0, 1], ![0, 2, 15, 1], ![0, 24, 6, 1], ![1, 18, 11, 1],
          ![0, 1, -16, 1]])))

theorem oneOneThreeUpgradeRepresentative040_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative040Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative040_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative040Code
        oneOneThreeUpgradeRepresentative040Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 040. -/
def oneOneThreeUpgradeRepresentative040 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative040Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative040_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative040Witnesses
  checked := oneOneThreeUpgradeRepresentative040_checked

theorem oneOneThreeUpgradeRepresentative040_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative040Code)
        ![1, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative040_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative040Code) :=
  oneOneThreeUpgradeRepresentative040.universal_of_fifteen
    ⟨![1, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative040Code)
            ![1, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative040_fifteen_checked⟩

/-- Escalation code for representative 041. -/
def oneOneThreeUpgradeRepresentative041Code : OneOneThreeUpgradeCode :=
  (5, 5, 11)

/-- Finite witness vectors for representative 041. -/
def oneOneThreeUpgradeRepresentative041Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![0, 0, 1, 2], ![0, 0, -4, 1],
    ![0, 1, 2, 2], ![2, 3, -4, 1], ![0, 0, 3, 2], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative041_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative041Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative041_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative041Code
        oneOneThreeUpgradeRepresentative041Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 041. -/
def oneOneThreeUpgradeRepresentative041 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative041Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative041_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative041Witnesses
  checked := oneOneThreeUpgradeRepresentative041_checked

/-- Escalation code for representative 042. -/
def oneOneThreeUpgradeRepresentative042Code : OneOneThreeUpgradeCode :=
  (5, 5, 12)

/-- Finite witness vectors for representative 042. -/
def oneOneThreeUpgradeRepresentative042Witnesses : Fin 67 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![1, 3, -2, 1], ![0, 3, -3, 1], ![1, 1, -4, 1],
    ![0, 2, 3, 1], ![1, 4, -4, 1], ![0, 7, 1, 1], ![0, 8, 0, 1], ![0, 6, 3, 1],
    ![0, 2, -6, 1], ![1, 1, 5, 1], ![1, 6, 4, 1], ![0, 10, 1, 1], ![0, 6, -6, 1],
    ![2, 9, 3, 1], ![0, 3, 6, 1], ![1, 7, 5, 1], ![0, 1, -8, 1], ![0, 11, 3, 1],
    ![0, 4, -8, 1], ![0, 13, 1, 1], ![1, 11, 4, 1], ![0, 0, -9, 1], ![0, 7, -8, 1],
    ![0, 14, -3, 1], ![1, 8, -8, 1], ![2, 5, -9, 1], ![1, 9, -8, 1], ![2, 15, -3, 1],
    ![0, 10, -8, 1], ![0, 0, 9, 1], ![0, 12, 6, 1], ![0, 9, -9, 1], ![0, 17, 0, 1],
    ![1, 17, 1, 1], ![0, 15, -6, 1], ![1, 3, -11, 1], ![0, 1, 10, 1], ![0, 8, 9, 1],
    ![0, 4, 10, 1], ![0, 9, 9, 1], ![2, 15, 6, 1], ![0, 19, 1, 1], ![0, 3, -12, 1],
    ![4, 14, 7, 1], ![0, 5, -12, 1], ![2, 14, -9, 1], ![0, 16, -8, 1], ![2, 12, 9, 1],
    ![0, 10, 10, 1], ![0, 20, 3, 1], ![1, 17, -8, 1], ![0, 21, -3, 1], ![0, 2, 12, 1],
    ![2, 14, 9, 1], ![0, 20, -6, 1], ![0, 17, -9, 1], ![0, 6, 12, 1], ![1, 14, -11, 1],
    ![0, 12, -12, 1], ![0, 18, -9, 1], ![1, 23, -2, 1], ![0, 23, -3, 1], ![1, 6, -14, 1],
    ![0, 17, 9, 1], ![0, 14, -12, 1]]

theorem oneOneThreeUpgradeRepresentative042_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative042Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative042_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative042Code
        oneOneThreeUpgradeRepresentative042Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 042. -/
def oneOneThreeUpgradeRepresentative042 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative042Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative042_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative042Witnesses
  checked := oneOneThreeUpgradeRepresentative042_checked

theorem oneOneThreeUpgradeRepresentative042_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative042Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative042_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative042Code) :=
  oneOneThreeUpgradeRepresentative042.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative042Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative042_fifteen_checked⟩

/-- Escalation code for representative 043. -/
def oneOneThreeUpgradeRepresentative043Code : OneOneThreeUpgradeCode :=
  (5, 5, 13)

/-- Finite witness vectors for representative 043. -/
def oneOneThreeUpgradeRepresentative043Witnesses : Fin 55 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, -3, 1], ![2, 2, -1, 2], ![1, 2, -4, 1],
    ![-1, 1, -5, 2], ![0, 3, 3, 1], ![0, 6, -3, 2], ![0, 5, 3, 1], ![0, 3, -6, 2],
    ![0, 3, -6, 1], ![0, 4, 3, 2], ![0, 5, -6, 1], ![0, 9, 0, 2], ![1, 3, -7, 1],
    ![0, 10, -3, 2], ![0, 2, 6, 1], ![-1, 4, -8, 2], ![1, 10, -5, 1], ![0, 0, -9, 2],
    ![0, 6, 6, 1], ![0, 1, 6, 2], ![0, 0, -9, 1], ![2, 12, 1, 2], ![2, 3, -9, 1],
    ![-1, 2, -10, 2], ![0, 1, 8, 1], ![0, 2, 7, 2], ![0, 1, -10, 1], ![0, 13, -6, 2],
    ![0, 4, -10, 1], ![0, 2, -11, 2], ![0, 0, 9, 1], ![-1, 2, 8, 2], ![0, 7, -10, 1],
    ![0, 8, 7, 2], ![1, 8, -10, 1], ![-1, 7, -11, 2], ![0, 10, 8, 1], ![0, 0, 9, 2],
    ![0, 8, 9, 1], ![-1, 8, 8, 2], ![0, 2, -12, 1], ![4, 16, 3, 2], ![3, 3, -12, 1],
    ![4, 13, 6, 2], ![0, 6, -12, 1], ![4, 6, 9, 2], ![0, 13, -10, 1], ![-1, 4, 10, 2],
    ![1, 2, -13, 1], ![0, 14, 7, 2], ![2, 4, -13, 1], ![1, 2, -14, 2], ![1, 6, -13, 1]]

theorem oneOneThreeUpgradeRepresentative043_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative043Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative043_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative043Code
        oneOneThreeUpgradeRepresentative043Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 043. -/
def oneOneThreeUpgradeRepresentative043 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative043Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative043_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative043Witnesses
  checked := oneOneThreeUpgradeRepresentative043_checked

theorem oneOneThreeUpgradeRepresentative043_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative043Code)
        ![-1, -1, -1, 2] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative043_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative043Code) :=
  oneOneThreeUpgradeRepresentative043.universal_of_fifteen
    ⟨![-1, -1, -1, 2],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative043Code)
            ![-1, -1, -1, 2]).symm.trans
        oneOneThreeUpgradeRepresentative043_fifteen_checked⟩

/-- Escalation code for representative 044. -/
def oneOneThreeUpgradeRepresentative044Code : OneOneThreeUpgradeCode :=
  (5, 5, 14)

/-- Finite witness vectors for representative 044. -/
def oneOneThreeUpgradeRepresentative044Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, -2, 1], ![0, 0, 0, 0], ![2, 3, -2, 1], ![0, 5, -1, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative044_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative044Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative044_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative044Code
        oneOneThreeUpgradeRepresentative044Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 044. -/
def oneOneThreeUpgradeRepresentative044 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative044Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative044_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative044Witnesses
  checked := oneOneThreeUpgradeRepresentative044_checked

theorem oneOneThreeUpgradeRepresentative044_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative044Code)
        ![0, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative044_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative044Code) :=
  oneOneThreeUpgradeRepresentative044.universal_of_fifteen
    ⟨![0, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative044Code)
            ![0, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative044_fifteen_checked⟩

/-- Escalation code for representative 045. -/
def oneOneThreeUpgradeRepresentative045Code : OneOneThreeUpgradeCode :=
  (5, 5, 15)

/-- Finite witness vectors for representative 045. -/
def oneOneThreeUpgradeRepresentative045Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 3, -3, 1], ![0, 4, -3, 2], ![0, 5, -3, 1],
    ![0, 1, -6, 2], ![0, 2, 3, 1], ![2, 6, -1, 2], ![0, 2, -6, 1], ![-1, 3, -7, 2],
    ![0, 6, 3, 1], ![2, 4, -7, 2], ![0, 6, -6, 1], ![0, 9, 0, 2], ![2, 8, 3, 1],
    ![0, 0, -9, 2], ![1, 2, -8, 1], ![0, 11, -4, 2], ![0, 3, 6, 1], ![0, 2, 5, 2],
    ![0, 0, -9, 1], ![1, 2, -10, 2], ![0, 1, 7, 1]]

theorem oneOneThreeUpgradeRepresentative045_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative045Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative045_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative045Code
        oneOneThreeUpgradeRepresentative045Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 045. -/
def oneOneThreeUpgradeRepresentative045 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative045Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative045_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative045Witnesses
  checked := oneOneThreeUpgradeRepresentative045_checked

theorem oneOneThreeUpgradeRepresentative045_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative045Code)
        ![-1, 0, -4, 2] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative045_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative045Code) :=
  oneOneThreeUpgradeRepresentative045.universal_of_fifteen
    ⟨![-1, 0, -4, 2],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative045Code)
            ![-1, 0, -4, 2]).symm.trans
        oneOneThreeUpgradeRepresentative045_fifteen_checked⟩

/-- Escalation code for representative 046. -/
def oneOneThreeUpgradeRepresentative046Code : OneOneThreeUpgradeCode :=
  (5, 5, 16)

/-- Finite witness vectors for representative 046. -/
def oneOneThreeUpgradeRepresentative046Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, -4, 1]]

theorem oneOneThreeUpgradeRepresentative046_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative046Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative046_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative046Code
        oneOneThreeUpgradeRepresentative046Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 046. -/
def oneOneThreeUpgradeRepresentative046 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative046Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative046_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative046Witnesses
  checked := oneOneThreeUpgradeRepresentative046_checked

theorem oneOneThreeUpgradeRepresentative046_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative046Code)
        ![0, 2, -3, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative046_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative046Code) :=
  oneOneThreeUpgradeRepresentative046.universal_of_fifteen
    ⟨![0, 2, -3, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative046Code)
            ![0, 2, -3, 1]).symm.trans
        oneOneThreeUpgradeRepresentative046_fifteen_checked⟩

/-- Escalation code for representative 047. -/
def oneOneThreeUpgradeRepresentative047Code : OneOneThreeUpgradeCode :=
  (5, 6, 8)

/-- Finite witness vectors for representative 047. -/
def oneOneThreeUpgradeRepresentative047Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 3, -1, 1], ![0, 0, 3, 1], ![0, 4, 2, 1],
    ![5, 1, 2, 1], ![2, 0, 4, 1], ![0, 3, 4, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative047_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative047Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative047_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative047Code
        oneOneThreeUpgradeRepresentative047Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 047. -/
def oneOneThreeUpgradeRepresentative047 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative047Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative047_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative047Witnesses
  checked := oneOneThreeUpgradeRepresentative047_checked

theorem oneOneThreeUpgradeRepresentative047_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative047Code)
        ![2, 0, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative047_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative047Code) :=
  oneOneThreeUpgradeRepresentative047.universal_of_fifteen
    ⟨![2, 0, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative047Code)
            ![2, 0, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative047_fifteen_checked⟩

/-- Escalation code for representative 048. -/
def oneOneThreeUpgradeRepresentative048Code : OneOneThreeUpgradeCode :=
  (5, 6, 9)

/-- Finite witness vectors for representative 048. -/
def oneOneThreeUpgradeRepresentative048Witnesses : Fin 75 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, -2, 1], ![0, 1, -3, 1], ![1, 4, -2, 1],
    ![0, 3, 3, 1], ![0, 4, 3, 1], ![0, 7, 0, 1], ![0, 6, -3, 1], ![1, -1, 5, 1],
    ![0, 8, -2, 1], ![0, 9, 0, 1], ![2, 0, -6, 1], ![0, 1, 6, 1], ![0, 4, -6, 1],
    ![1, 7, -5, 1], ![0, 10, -3, 1], ![0, -1, 7, 1], ![0, 2, 7, 1], ![1, 3, 7, 1],
    ![1, 4, 7, 1], ![0, 5, 7, 1], ![0, 12, 3, 1], ![1, 13, -2, 1], ![7, 8, 5, 1],
    ![0, 13, 3, 1], ![0, 0, -9, 1], ![2, 1, -9, 1], ![0, 0, 9, 1], ![1, 15, 1, 1],
    ![0, 12, -6, 1], ![0, 15, -3, 1], ![0, 16, 0, 1], ![0, 7, -9, 1], ![1, 10, -8, 1],
    ![0, 7, 9, 1], ![1, 12, 7, 1], ![0, 9, -9, 1], ![1, 16, 4, 1], ![0, -1, -11, 1],
    ![0, 2, -11, 1], ![0, 15, 6, 1], ![0, 14, 7, 1], ![0, 5, -11, 1], ![2, 8, 10, 1],
    ![1, 17, 5, 1], ![1, 18, 4, 1], ![0, 1, -12, 1], ![0, 8, -11, 1], ![1, 15, -8, 1],
    ![0, 20, -2, 1], ![0, 3, 12, 1], ![0, 4, 12, 1], ![0, 17, 7, 1], ![1, 20, -4, 1],
    ![0, 11, -11, 1], ![1, 2, -13, 1], ![0, 19, 6, 1], ![0, 16, -9, 1], ![1, 5, -13, 1],
    ![0, 10, -12, 1], ![1, 13, -11, 1], ![0, 22, 3, 1], ![1, 15, 10, 1], ![0, 14, -11, 1],
    ![0, 21, -6, 1], ![0, 18, -9, 1], ![1, -1, 14, 1], ![0, 12, 12, 1], ![1, 9, 13, 1],
    ![0, 22, -6, 1], ![0, 13, 12, 1], ![0, 24, -3, 1], ![1, 23, 5, 1], ![2, 0, -15, 1]]

theorem oneOneThreeUpgradeRepresentative048_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative048Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative048_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative048Code
        oneOneThreeUpgradeRepresentative048Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 048. -/
def oneOneThreeUpgradeRepresentative048 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative048Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative048_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative048Witnesses
  checked := oneOneThreeUpgradeRepresentative048_checked

end Freely290
