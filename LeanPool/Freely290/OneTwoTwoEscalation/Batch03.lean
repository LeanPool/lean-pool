/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoTwoEscalation.Batch01
public import LeanPool.Freely290.OneTwoTwoEscalation.Batch02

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

/-- Finite witness vectors for representative 071. -/
def oneTwoTwoUpgradeRepresentative071Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -2, 1], ![0, -2, 2, 1], ![0, 0, -4, 1], ![2, 0, -4, 1],
    ![0, 0, 4, 1], ![0, -4, -4, 1], ![2, -4, -4, 1], ![0, -2, -6, 1], ![0, 2, -6, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative071_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative071Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative071_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative071Code
        oneTwoTwoUpgradeRepresentative071Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 071. -/
def oneTwoTwoUpgradeRepresentative071 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative071Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative071_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative071Witnesses
  checked := oneTwoTwoUpgradeRepresentative071_checked

/-- Escalation code for representative 072. -/
def oneTwoTwoUpgradeRepresentative072Code : OneTwoTwoUpgradeCode :=
  (7, 9, 10)

/-- Finite witness vectors for representative 072. -/
def oneTwoTwoUpgradeRepresentative072Witnesses : Fin 36 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, 0, -3, 1], ![-1, 2, 1, 1], ![0, -2, -4, 1], ![-1, -4, -3, 1],
    ![0, 4, 0, 1], ![-1, 4, -3, 1], ![0, 2, 4, 1], ![-1, 0, 5, 1], ![1, -2, 5, 1],
    ![-1, -2, -7, 1], ![-1, 2, -7, 1], ![1, 6, -3, 1], ![-1, 4, 5, 1], ![0, -8, 0, 1],
    ![-1, -8, -3, 1], ![0, -4, -8, 1], ![-1, -6, -7, 1], ![0, 4, -8, 1], ![-1, 8, -3, 1],
    ![-1, 6, -7, 1], ![3, 8, -3, 1], ![-1, -8, 5, 1], ![-1, -10, 1, 1], ![-1, -2, 9, 1],
    ![-1, 2, 9, 1], ![-1, 0, -11, 1], ![0, -8, -8, 1], ![-1, 10, 1, 1], ![-1, -4, -11, 1],
    ![0, 10, -4, 1], ![-1, 4, -11, 1], ![-1, -10, -7, 1], ![0, 2, -12, 1], ![-1, 6, 9, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative072_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative072Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative072_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative072Code
        oneTwoTwoUpgradeRepresentative072Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 072. -/
def oneTwoTwoUpgradeRepresentative072 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative072Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative072_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative072Witnesses
  checked := oneTwoTwoUpgradeRepresentative072_checked

/-- Escalation code for representative 073. -/
def oneTwoTwoUpgradeRepresentative073Code : OneTwoTwoUpgradeCode :=
  (7, 9, 11)

/-- Finite witness vectors for representative 073. -/
def oneTwoTwoUpgradeRepresentative073Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, 0, 0, 1], ![0, 0, 2, 1], ![0, -4, 0, 1], ![2, -4, 0, 1],
    ![0, -4, 2, 1], ![0, 0, 4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative073_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative073Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative073_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative073Code
        oneTwoTwoUpgradeRepresentative073Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 073. -/
def oneTwoTwoUpgradeRepresentative073 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative073Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative073_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative073Witnesses
  checked := oneTwoTwoUpgradeRepresentative073_checked

/-- Escalation code for representative 074. -/
def oneTwoTwoUpgradeRepresentative074Code : OneTwoTwoUpgradeCode :=
  (7, 9, 12)

/-- Finite witness vectors for representative 074. -/
def oneTwoTwoUpgradeRepresentative074Witnesses : Fin 20 → (Fin 4 → ℤ) :=
  ![![-1, -2, -1, 1], ![-1, 2, -1, 1], ![0, -2, -4, 1], ![-1, 0, -5, 1], ![-1, 0, 3, 1],
    ![0, 4, 0, 1], ![-1, -4, -5, 1], ![-1, -4, 3, 1], ![-1, 4, -5, 1], ![-1, 4, 3, 1],
    ![-1, 6, -1, 1], ![0, 0, -8, 1], ![0, 6, -4, 1], ![2, 6, -4, 1], ![0, -4, -8, 1],
    ![-1, -2, -9, 1], ![-1, 2, -9, 1], ![-1, -2, 7, 1], ![-1, 2, 7, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative074_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative074Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative074_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative074Code
        oneTwoTwoUpgradeRepresentative074Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 074. -/
def oneTwoTwoUpgradeRepresentative074 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative074Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative074_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative074Witnesses
  checked := oneTwoTwoUpgradeRepresentative074_checked

/-- Escalation code for representative 075. -/
def oneTwoTwoUpgradeRepresentative075Code : OneTwoTwoUpgradeCode :=
  (7, 9, 13)

/-- Finite witness vectors for representative 075. -/
def oneTwoTwoUpgradeRepresentative075Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative075_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative075Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative075_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative075Code
        oneTwoTwoUpgradeRepresentative075Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 075. -/
def oneTwoTwoUpgradeRepresentative075 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative075Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative075_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative075Witnesses
  checked := oneTwoTwoUpgradeRepresentative075_checked

/-- Escalation code for representative 076. -/
def oneTwoTwoUpgradeRepresentative076Code : OneTwoTwoUpgradeCode :=
  (7, 10, 10)

/-- Finite witness vectors for representative 076. -/
def oneTwoTwoUpgradeRepresentative076Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![-1, 0, -3, 1], ![0, -2, 2, 1], ![-1, 1, -4, 1], ![0, 1, 3, 1],
    ![-1, 2, 3, 1], ![-1, 1, 4, 1], ![0, -2, -6, 1], ![-1, 0, 5, 1], ![2, -1, 5, 1],
    ![-1, 3, -6, 1], ![-1, -1, 6, 1], ![-1, -4, -7, 1], ![0, 0, -8, 1], ![-1, -3, -8, 1],
    ![-1, -2, 7, 1], ![0, -3, 7, 1], ![-1, -2, -9, 1], ![0, -3, -9, 1], ![0, 0, 8, 1],
    ![-1, -3, 8, 1], ![-1, -1, -10, 1], ![1, -6, 7, 1], ![0, 2, -10, 1], ![1, 0, 9, 1],
    ![0, 5, -9, 1], ![-1, 0, -11, 1], ![-1, 5, 8, 1], ![-1, 6, -9, 1], ![-1, 4, 9, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative076_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative076Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative076_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative076Code
        oneTwoTwoUpgradeRepresentative076Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 076. -/
def oneTwoTwoUpgradeRepresentative076 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative076Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative076_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative076Witnesses
  checked := oneTwoTwoUpgradeRepresentative076_checked

/-- Escalation code for representative 077. -/
def oneTwoTwoUpgradeRepresentative077Code : OneTwoTwoUpgradeCode :=
  (7, 10, 11)

/-- Finite witness vectors for representative 077. -/
def oneTwoTwoUpgradeRepresentative077Witnesses : Fin 24 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, -3, 0, 1], ![0, 0, 2, 1], ![-1, -3, 2, 1], ![-1, 3, 1, 1],
    ![-1, -5, 1, 1], ![0, 0, 4, 1], ![-1, -3, 4, 1], ![-1, -5, 3, 1], ![0, -2, 5, 1],
    ![-1, 5, 2, 1], ![0, 6, -1, 1], ![-1, 3, 5, 1], ![-1, -3, 6, 1], ![-1, 5, 4, 1],
    ![0, 6, 3, 1], ![0, -2, 7, 1], ![1, -9, -1, 1], ![1, -9, 1, 1], ![-1, 3, 7, 1],
    ![-1, -5, 7, 1], ![-1, -3, -10, 1], ![0, -10, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative077_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative077Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative077_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative077Code
        oneTwoTwoUpgradeRepresentative077Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 077. -/
def oneTwoTwoUpgradeRepresentative077 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative077Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative077_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative077Witnesses
  checked := oneTwoTwoUpgradeRepresentative077_checked

/-- Escalation code for representative 078. -/
def oneTwoTwoUpgradeRepresentative078Code : OneTwoTwoUpgradeCode :=
  (7, 10, 12)

/-- Finite witness vectors for representative 078. -/
def oneTwoTwoUpgradeRepresentative078Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, -2, 1, 1], ![-1, -1, 2, 1], ![-1, 0, -5, 1], ![-1, 0, 3, 1],
    ![-1, -1, -6, 1], ![1, -4, -5, 1], ![-1, 1, 4, 1], ![-1, -2, -7, 1], ![0, -3, -7, 1],
    ![0, 1, 5, 1], ![-1, 2, 5, 1], ![-1, -3, -8, 1], ![0, -2, 6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative078_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative078Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative078_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative078Code
        oneTwoTwoUpgradeRepresentative078Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 078. -/
def oneTwoTwoUpgradeRepresentative078 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative078Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative078_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative078Witnesses
  checked := oneTwoTwoUpgradeRepresentative078_checked

/-- Escalation code for representative 079. -/
def oneTwoTwoUpgradeRepresentative079Code : OneTwoTwoUpgradeCode :=
  (7, 10, 13)

/-- Finite witness vectors for representative 079. -/
def oneTwoTwoUpgradeRepresentative079Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![-1, 1, -1, 1], ![-1, -3, -3, 1], ![-1, -3, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative079_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative079Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative079_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative079Code
        oneTwoTwoUpgradeRepresentative079Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 079. -/
def oneTwoTwoUpgradeRepresentative079 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative079Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative079_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative079Witnesses
  checked := oneTwoTwoUpgradeRepresentative079_checked

/-- Escalation code for representative 080. -/
def oneTwoTwoUpgradeRepresentative080Code : OneTwoTwoUpgradeCode :=
  (7, 11, 11)

/-- Finite witness vectors for representative 080. -/
def oneTwoTwoUpgradeRepresentative080Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative080_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative080Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative080_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative080Code
        oneTwoTwoUpgradeRepresentative080Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 080. -/
def oneTwoTwoUpgradeRepresentative080 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative080Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative080_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative080Witnesses
  checked := oneTwoTwoUpgradeRepresentative080_checked

/-- Escalation code for representative 081. -/
def oneTwoTwoUpgradeRepresentative081Code : OneTwoTwoUpgradeCode :=
  (7, 11, 12)

/-- Finite witness vectors for representative 081. -/
def oneTwoTwoUpgradeRepresentative081Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![-1, -1, -3, 1], ![-1, 1, -3, 1], ![0, -1, 2, 1], ![-1, 0, -5, 1], ![-1, 0, 3, 1],
    ![-1, 2, -5, 1], ![-1, 2, 3, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative081_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative081Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative081_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative081Code
        oneTwoTwoUpgradeRepresentative081Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 081. -/
def oneTwoTwoUpgradeRepresentative081 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative081Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative081_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative081Witnesses
  checked := oneTwoTwoUpgradeRepresentative081_checked

/-- Escalation code for representative 082. -/
def oneTwoTwoUpgradeRepresentative082Code : OneTwoTwoUpgradeCode :=
  (8, 7, 7)

/-- Finite witness vectors for representative 082. -/
def oneTwoTwoUpgradeRepresentative082Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![-1, 0, 1, 1], ![-1, 1, 2, 1], ![-1, 0, 3, 1], ![-1, 2, 3, 1], ![-1, 1, 4, 1],
    ![0, 2, 4, 1], ![-1, 0, 5, 1], ![-1, 2, 5, 1], ![0, 4, 4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative082_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative082Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative082_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative082Code
        oneTwoTwoUpgradeRepresentative082Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 082. -/
def oneTwoTwoUpgradeRepresentative082 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative082Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative082_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative082Witnesses
  checked := oneTwoTwoUpgradeRepresentative082_checked

/-- Escalation code for representative 083. -/
def oneTwoTwoUpgradeRepresentative083Code : OneTwoTwoUpgradeCode :=
  (8, 7, 8)

/-- Finite witness vectors for representative 083. -/
def oneTwoTwoUpgradeRepresentative083Witnesses : Fin 38 → (Fin 4 → ℤ) :=
  ![![-1, 1, 0, 1], ![-1, 0, 2, 1], ![-1, 2, 2, 1], ![0, 3, -2, 1], ![0, 4, 0, 1],
    ![-1, 4, 2, 1], ![-1, 5, 0, 1], ![0, 5, -2, 1], ![-1, 0, -6, 1], ![-1, 2, -6, 1],
    ![-1, 6, 2, 1], ![1, 3, -6, 1], ![-1, 4, -6, 1], ![0, 7, -2, 1], ![1, 6, 4, 1],
    ![-1, 1, -8, 1], ![0, 2, -8, 1], ![-1, 1, 8, 1], ![0, 2, 8, 1], ![-1, 3, 8, 1],
    ![-1, -9, 0, 1], ![-1, 5, -8, 1], ![0, 7, 6, 1], ![-1, 5, 8, 1], ![-1, 8, -6, 1],
    ![0, 10, 0, 1], ![-1, 0, 10, 1], ![-1, 2, 10, 1], ![3, 8, 6, 1], ![-1, 7, 8, 1],
    ![-1, 4, 10, 1], ![0, 8, -8, 1], ![1, -11, 2, 1], ![-1, 10, -6, 1], ![2, 6, -10, 1],
    ![-1, 6, 10, 1], ![0, 7, -10, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative083_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative083Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative083_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative083Code
        oneTwoTwoUpgradeRepresentative083Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 083. -/
def oneTwoTwoUpgradeRepresentative083 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative083Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative083_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative083Witnesses
  checked := oneTwoTwoUpgradeRepresentative083_checked

/-- Escalation code for representative 084. -/
def oneTwoTwoUpgradeRepresentative084Code : OneTwoTwoUpgradeCode :=
  (8, 7, 9)

/-- Finite witness vectors for representative 084. -/
def oneTwoTwoUpgradeRepresentative084Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![-1, 1, 0, 1], ![0, 2, 0, 1], ![-1, 3, 0, 1], ![-1, 1, -4, 1], ![0, 2, -4, 1],
    ![-1, 1, 4, 1], ![-1, 5, 0, 1], ![-1, 3, 4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative084_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative084Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative084_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative084Code
        oneTwoTwoUpgradeRepresentative084Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 084. -/
def oneTwoTwoUpgradeRepresentative084 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative084Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative084_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative084Witnesses
  checked := oneTwoTwoUpgradeRepresentative084_checked

/-- Escalation code for representative 085. -/
def oneTwoTwoUpgradeRepresentative085Code : OneTwoTwoUpgradeCode :=
  (8, 7, 10)

/-- Finite witness vectors for representative 085. -/
def oneTwoTwoUpgradeRepresentative085Witnesses : Fin 30 → (Fin 4 → ℤ) :=
  ![![-1, 0, -2, 1], ![-1, 2, -2, 1], ![-1, 3, 0, 1], ![1, 0, -4, 1], ![-1, 4, -2, 1],
    ![3, 1, -4, 1], ![-1, 5, 0, 1], ![0, 1, -6, 1], ![0, 5, 2, 1], ![-1, 6, -2, 1],
    ![1, 4, 4, 1], ![-1, 0, 6, 1], ![-1, 2, 6, 1], ![-1, 1, -8, 1], ![0, 2, -8, 1],
    ![-1, 3, -8, 1], ![-1, 8, -2, 1], ![0, 4, -8, 1], ![1, 5, 6, 1], ![-1, 1, 8, 1],
    ![-1, 6, 6, 1], ![-1, 0, -10, 1], ![-1, 2, -10, 1], ![0, 4, 8, 1], ![1, 3, -10, 1],
    ![-1, 4, -10, 1], ![6, 1, 8, 1], ![-1, 8, 6, 1], ![0, 6, 8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative085_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative085Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative085_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative085Code
        oneTwoTwoUpgradeRepresentative085Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 085. -/
def oneTwoTwoUpgradeRepresentative085 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative085Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative085_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative085Witnesses
  checked := oneTwoTwoUpgradeRepresentative085_checked

/-- Escalation code for representative 086. -/
def oneTwoTwoUpgradeRepresentative086Code : OneTwoTwoUpgradeCode :=
  (8, 7, 11)

/-- Finite witness vectors for representative 086. -/
def oneTwoTwoUpgradeRepresentative086Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![-1, 1, 0, 1], ![0, 1, 1, 1], ![-1, 1, 2, 1], ![0, 2, 2, 1], ![-1, 3, 2, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative086_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative086Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative086_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative086Code
        oneTwoTwoUpgradeRepresentative086Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 086. -/
def oneTwoTwoUpgradeRepresentative086 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative086Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative086_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative086Witnesses
  checked := oneTwoTwoUpgradeRepresentative086_checked

/-- Escalation code for representative 087. -/
def oneTwoTwoUpgradeRepresentative087Code : OneTwoTwoUpgradeCode :=
  (8, 7, 12)

/-- Finite witness vectors for representative 087. -/
def oneTwoTwoUpgradeRepresentative087Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![-1, 1, 0, 1], ![0, 2, 0, 1], ![-1, 0, 2, 1], ![-1, 2, 2, 1], ![0, 4, 0, 1],
    ![-1, 0, -6, 1], ![-1, 2, -6, 1], ![1, 0, 4, 1], ![1, 2, 4, 1], ![-1, 4, -6, 1],
    ![2, 3, 4, 1], ![-1, 1, -8, 1], ![-1, 7, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative087_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative087Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative087_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative087Code
        oneTwoTwoUpgradeRepresentative087Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 087. -/
def oneTwoTwoUpgradeRepresentative087 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative087Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative087_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative087Witnesses
  checked := oneTwoTwoUpgradeRepresentative087_checked

/-- Escalation code for representative 088. -/
def oneTwoTwoUpgradeRepresentative088Code : OneTwoTwoUpgradeCode :=
  (8, 7, 13)

/-- Finite witness vectors for representative 088. -/
def oneTwoTwoUpgradeRepresentative088Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative088_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative088Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative088_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative088Code
        oneTwoTwoUpgradeRepresentative088Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 088. -/
def oneTwoTwoUpgradeRepresentative088 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative088Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative088_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative088Witnesses
  checked := oneTwoTwoUpgradeRepresentative088_checked

/-- Escalation code for representative 089. -/
def oneTwoTwoUpgradeRepresentative089Code : OneTwoTwoUpgradeCode :=
  (8, 8, 8)

/-- Finite witness vectors for representative 089. -/
def oneTwoTwoUpgradeRepresentative089Witnesses : Fin 37 → (Fin 4 → ℤ) :=
  ![![-1, -1, -1, 1], ![-1, 0, 2, 1], ![-1, 1, -3, 1], ![0, 1, 3, 1], ![-1, -2, -4, 1],
    ![-1, -2, 4, 1], ![0, 1, -5, 1], ![-1, 1, 5, 1], ![-1, 0, -6, 1], ![0, -2, -6, 1],
    ![1, 2, -6, 1], ![-1, -5, -5, 1], ![1, -1, -7, 1], ![-1, -1, 7, 1], ![-1, 4, 6, 1],
    ![0, 0, -8, 1], ![-1, 2, -8, 1], ![0, 0, 8, 1], ![-1, 2, 8, 1], ![-1, -1, -9, 1],
    ![0, 5, 7, 1], ![0, -3, -9, 1], ![1, -1, 9, 1], ![-1, -3, 9, 1], ![0, 3, 9, 1],
    ![-1, -6, 8, 1], ![-1, 0, 10, 1], ![-1, -4, -10, 1], ![-1, 4, -10, 1],
    ![-1, 1, -11, 1], ![0, -8, -8, 1], ![1, -7, -9, 1], ![-1, 7, -9, 1], ![2, -1, 11, 1],
    ![-1, 3, 11, 1], ![-1, -2, -12, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative089_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative089Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative089_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative089Code
        oneTwoTwoUpgradeRepresentative089Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 089. -/
def oneTwoTwoUpgradeRepresentative089 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative089Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative089_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative089Witnesses
  checked := oneTwoTwoUpgradeRepresentative089_checked

/-- Escalation code for representative 090. -/
def oneTwoTwoUpgradeRepresentative090Code : OneTwoTwoUpgradeCode :=
  (8, 8, 9)

/-- Finite witness vectors for representative 090. -/
def oneTwoTwoUpgradeRepresentative090Witnesses : Fin 34 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, -2, -2, 1], ![-1, -2, 2, 1], ![0, 0, -4, 1], ![-1, 2, -4, 1],
    ![0, 0, 4, 1], ![-1, 2, 4, 1], ![1, -4, -4, 1], ![-1, -2, -6, 1], ![1, -4, 4, 1],
    ![-1, 6, -2, 1], ![-1, -2, 6, 1], ![0, 4, -6, 1], ![-1, -6, 4, 1], ![0, 0, -8, 1],
    ![-1, 2, -8, 1], ![1, -8, -2, 1], ![-1, 6, -6, 1], ![0, 0, 8, 1], ![-1, 2, 8, 1],
    ![-1, 6, 6, 1], ![3, -2, 8, 1], ![-1, -6, -8, 1], ![-1, -2, -10, 1],
    ![-1, -10, -2, 1], ![-1, -10, 2, 1], ![-1, -6, 8, 1], ![0, 4, -10, 1],
    ![-1, -2, 10, 1], ![-1, 10, -4, 1], ![2, 2, 10, 1], ![-1, -10, -6, 1],
    ![-1, 6, -10, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative090_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative090Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative090_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative090Code
        oneTwoTwoUpgradeRepresentative090Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 090. -/
def oneTwoTwoUpgradeRepresentative090 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative090Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative090_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative090Witnesses
  checked := oneTwoTwoUpgradeRepresentative090_checked

/-- Escalation code for representative 091. -/
def oneTwoTwoUpgradeRepresentative091Code : OneTwoTwoUpgradeCode :=
  (8, 8, 10)

/-- Finite witness vectors for representative 091. -/
def oneTwoTwoUpgradeRepresentative091Witnesses : Fin 29 → (Fin 4 → ℤ) :=
  ![![-1, 0, -2, 1], ![-1, -1, -3, 1], ![1, 1, -3, 1], ![-1, -2, -4, 1], ![1, -1, 3, 1],
    ![-1, -3, 3, 1], ![-1, -2, 4, 1], ![0, 3, -5, 1], ![-1, -1, 5, 1], ![0, -4, 4, 1],
    ![-1, -4, -6, 1], ![-1, 0, 6, 1], ![-1, 3, -7, 1], ![0, 0, -8, 1], ![-1, 2, -8, 1],
    ![-1, 1, 7, 1], ![2, -4, 6, 1], ![-1, 1, -9, 1], ![1, 3, 7, 1], ![0, 0, 8, 1],
    ![-1, 2, 8, 1], ![-1, 0, -10, 1], ![0, -2, -10, 1], ![1, 2, -10, 1], ![0, 1, 9, 1],
    ![2, -1, 9, 1], ![-1, -1, -11, 1], ![-1, -6, 8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative091_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative091Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative091_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative091Code
        oneTwoTwoUpgradeRepresentative091Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 091. -/
def oneTwoTwoUpgradeRepresentative091 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative091Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative091_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative091Witnesses
  checked := oneTwoTwoUpgradeRepresentative091_checked

/-- Escalation code for representative 092. -/
def oneTwoTwoUpgradeRepresentative092Code : OneTwoTwoUpgradeCode :=
  (8, 8, 11)

/-- Finite witness vectors for representative 092. -/
def oneTwoTwoUpgradeRepresentative092Witnesses : Fin 22 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, 2, 0, 1], ![0, 0, 2, 1], ![-1, 2, 2, 1], ![-1, -4, 1, 1],
    ![-1, 4, 1, 1], ![0, 0, 4, 1], ![-1, 2, 4, 1], ![-1, 4, 3, 1], ![0, -6, 1, 1],
    ![-1, -6, 2, 1], ![1, 4, 4, 1], ![-1, -4, 5, 1], ![-1, 2, 6, 1], ![-1, -6, 4, 1],
    ![0, -8, 0, 1], ![1, -4, 6, 1], ![0, 2, 7, 1], ![2, 8, -1, 1], ![-1, -4, 7, 1],
    ![-1, 4, 7, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative092_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative092Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative092_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative092Code
        oneTwoTwoUpgradeRepresentative092Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 092. -/
def oneTwoTwoUpgradeRepresentative092 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative092Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative092_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative092Witnesses
  checked := oneTwoTwoUpgradeRepresentative092_checked

/-- Escalation code for representative 093. -/
def oneTwoTwoUpgradeRepresentative093Code : OneTwoTwoUpgradeCode :=
  (8, 8, 12)

/-- Finite witness vectors for representative 093. -/
def oneTwoTwoUpgradeRepresentative093Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, 1, 1, 1], ![-1, 0, 2, 1], ![-1, -1, -5, 1], ![-1, -1, 3, 1],
    ![-1, 0, -6, 1], ![0, -2, -6, 1], ![-1, -2, 4, 1], ![-1, 1, -7, 1], ![2, 2, 4, 1],
    ![0, -4, 4, 1], ![-1, -3, 5, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative093_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative093Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative093_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative093Code
        oneTwoTwoUpgradeRepresentative093Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 093. -/
def oneTwoTwoUpgradeRepresentative093 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative093Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative093_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative093Witnesses
  checked := oneTwoTwoUpgradeRepresentative093_checked

/-- Escalation code for representative 094. -/
def oneTwoTwoUpgradeRepresentative094Code : OneTwoTwoUpgradeCode :=
  (8, 8, 13)

/-- Finite witness vectors for representative 094. -/
def oneTwoTwoUpgradeRepresentative094Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-1, -2, -1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative094_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative094Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative094_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative094Code
        oneTwoTwoUpgradeRepresentative094Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 094. -/
def oneTwoTwoUpgradeRepresentative094 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative094Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative094_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative094Witnesses
  checked := oneTwoTwoUpgradeRepresentative094_checked

/-- Escalation code for representative 095. -/
def oneTwoTwoUpgradeRepresentative095Code : OneTwoTwoUpgradeCode :=
  (8, 9, 9)

/-- Finite witness vectors for representative 095. -/
def oneTwoTwoUpgradeRepresentative095Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -2, 1], ![0, -2, 2, 1], ![0, 0, -4, 1], ![1, -2, -4, 1],
    ![0, 0, 4, 1], ![0, -4, -4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative095_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative095Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative095_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative095Code
        oneTwoTwoUpgradeRepresentative095Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 095. -/
def oneTwoTwoUpgradeRepresentative095 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative095Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative095_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative095Witnesses
  checked := oneTwoTwoUpgradeRepresentative095_checked

/-- Escalation code for representative 096. -/
def oneTwoTwoUpgradeRepresentative096Code : OneTwoTwoUpgradeCode :=
  (8, 9, 10)

/-- Finite witness vectors for representative 096. -/
def oneTwoTwoUpgradeRepresentative096Witnesses : Fin 26 → (Fin 4 → ℤ) :=
  ![![-1, 0, -2, 1], ![1, -2, 0, 1], ![-1, -2, 2, 1], ![-1, 2, 2, 1], ![0, 2, -4, 1],
    ![-1, 4, -2, 1], ![0, -2, 4, 1], ![-1, -2, -6, 1], ![-1, 2, -6, 1], ![-1, -6, 2, 1],
    ![0, -6, -4, 1], ![-1, 0, 6, 1], ![-1, 6, 2, 1], ![0, 0, -8, 1], ![-1, -4, 6, 1],
    ![1, 2, -8, 1], ![-1, 4, 6, 1], ![-1, 6, -6, 1], ![-1, 8, -2, 1], ![0, 0, 8, 1],
    ![1, -2, 8, 1], ![-1, 0, -10, 1], ![0, -4, 8, 1], ![1, -10, 0, 1], ![-1, -4, -10, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative096_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative096Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative096_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative096Code
        oneTwoTwoUpgradeRepresentative096Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 096. -/
def oneTwoTwoUpgradeRepresentative096 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative096Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative096_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative096Witnesses
  checked := oneTwoTwoUpgradeRepresentative096_checked

/-- Escalation code for representative 097. -/
def oneTwoTwoUpgradeRepresentative097Code : OneTwoTwoUpgradeCode :=
  (8, 9, 11)

/-- Finite witness vectors for representative 097. -/
def oneTwoTwoUpgradeRepresentative097Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![-1, -2, -1, 1], ![-1, -2, 1, 1], ![-1, 2, 1, 1], ![0, -4, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative097_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative097Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative097_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative097Code
        oneTwoTwoUpgradeRepresentative097Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 097. -/
def oneTwoTwoUpgradeRepresentative097 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative097Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative097_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative097Witnesses
  checked := oneTwoTwoUpgradeRepresentative097_checked

/-- Escalation code for representative 098. -/
def oneTwoTwoUpgradeRepresentative098Code : OneTwoTwoUpgradeCode :=
  (8, 9, 12)

/-- Finite witness vectors for representative 098. -/
def oneTwoTwoUpgradeRepresentative098Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![-1, -2, -2, 1], ![-1, 2, -2, 1], ![-1, 0, 2, 1], ![0, 2, -4, 1], ![2, -2, 2, 1],
    ![-1, 0, -6, 1], ![2, 4, -2, 1], ![-1, 4, 2, 1], ![-1, -4, -6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative098_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative098Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative098_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative098Code
        oneTwoTwoUpgradeRepresentative098Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 098. -/
def oneTwoTwoUpgradeRepresentative098 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative098Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative098_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative098Witnesses
  checked := oneTwoTwoUpgradeRepresentative098_checked

/-- Escalation code for representative 099. -/
def oneTwoTwoUpgradeRepresentative099Code : OneTwoTwoUpgradeCode :=
  (8, 10, 10)

/-- Finite witness vectors for representative 099. -/
def oneTwoTwoUpgradeRepresentative099Witnesses : Fin 21 → (Fin 4 → ℤ) :=
  ![![-1, 0, -2, 1], ![-1, 1, 1, 1], ![-1, -3, -3, 1], ![-1, -1, 3, 1], ![-1, -1, -5, 1],
    ![0, 1, -5, 1], ![1, 0, 4, 1], ![-1, 2, 4, 1], ![0, -1, 5, 1], ![-1, -3, 5, 1],
    ![-1, 1, -7, 1], ![-1, 0, 6, 1], ![-1, 4, -6, 1], ![-1, -2, -8, 1], ![0, -5, -7, 1],
    ![2, -4, 6, 1], ![-1, 5, 5, 1], ![3, -1, 7, 1], ![-1, 3, 7, 1], ![-1, -2, 8, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative099_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative099Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative099_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative099Code
        oneTwoTwoUpgradeRepresentative099Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 099. -/
def oneTwoTwoUpgradeRepresentative099 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative099Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative099_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative099Witnesses
  checked := oneTwoTwoUpgradeRepresentative099_checked

/-- Escalation code for representative 100. -/
def oneTwoTwoUpgradeRepresentative100Code : OneTwoTwoUpgradeCode :=
  (8, 10, 11)

/-- Finite witness vectors for representative 100. -/
def oneTwoTwoUpgradeRepresentative100Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![-1, -2, 0, 1], ![0, -2, 1, 1], ![-1, -2, 2, 1], ![-1, -4, 1, 1], ![0, -2, 3, 1],
    ![-1, 4, -1, 1], ![-1, -2, 4, 1], ![1, -6, -1, 1], ![1, 4, 2, 1], ![-1, 4, 3, 1],
    ![2, 0, 5, 1], ![-1, -4, 5, 1], ![-1, -2, 6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative100_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative100Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative100_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative100Code
        oneTwoTwoUpgradeRepresentative100Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 100. -/
def oneTwoTwoUpgradeRepresentative100 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative100Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative100_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative100Witnesses
  checked := oneTwoTwoUpgradeRepresentative100_checked

/-- Escalation code for representative 101. -/
def oneTwoTwoUpgradeRepresentative101Code : OneTwoTwoUpgradeCode :=
  (8, 10, 12)

/-- Finite witness vectors for representative 101. -/
def oneTwoTwoUpgradeRepresentative101Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![-1, -1, -3, 1], ![0, 1, -3, 1], ![-1, 0, 2, 1], ![-1, 2, -4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative101_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative101Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative101_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative101Code
        oneTwoTwoUpgradeRepresentative101Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 101. -/
def oneTwoTwoUpgradeRepresentative101 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative101Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative101_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative101Witnesses
  checked := oneTwoTwoUpgradeRepresentative101_checked

/-- Escalation code for representative 102. -/
def oneTwoTwoUpgradeRepresentative102Code : OneTwoTwoUpgradeCode :=
  (8, 11, 11)

/-- Finite witness vectors for representative 102. -/
def oneTwoTwoUpgradeRepresentative102Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative102_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative102Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative102_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative102Code
        oneTwoTwoUpgradeRepresentative102Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 102. -/
def oneTwoTwoUpgradeRepresentative102 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative102Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative102_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative102Witnesses
  checked := oneTwoTwoUpgradeRepresentative102_checked

/-- Escalation code for representative 103. -/
def oneTwoTwoUpgradeRepresentative103Code : OneTwoTwoUpgradeCode :=
  (9, 7, 7)

/-- Finite witness vectors for representative 103. -/
def oneTwoTwoUpgradeRepresentative103Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, 1, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative103_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative103Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative103_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative103Code
        oneTwoTwoUpgradeRepresentative103Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 103. -/
def oneTwoTwoUpgradeRepresentative103 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative103Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative103_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative103Witnesses
  checked := oneTwoTwoUpgradeRepresentative103_checked

/-- Escalation code for representative 104. -/
def oneTwoTwoUpgradeRepresentative104Code : OneTwoTwoUpgradeCode :=
  (9, 7, 8)

/-- Finite witness vectors for representative 104. -/
def oneTwoTwoUpgradeRepresentative104Witnesses : Fin 24 → (Fin 4 → ℤ) :=
  ![![-1, 0, 1, 1], ![-2, 1, 2, 1], ![-1, 3, -1, 1], ![-2, 0, -4, 1], ![-2, 0, 4, 1],
    ![-2, 2, 4, 1], ![-1, 5, -1, 1], ![-2, 4, -4, 1], ![-2, 1, -6, 1], ![-1, 6, 1, 1],
    ![-2, 3, -6, 1], ![-1, 0, -7, 1], ![-2, 6, -4, 1], ![-2, 6, 4, 1], ![-2, 5, -6, 1],
    ![-1, 3, 7, 1], ![-1, 8, 1, 1], ![0, 0, 8, 1], ![0, 2, 8, 1], ![-2, 8, -4, 1],
    ![-2, 7, -6, 1], ![-2, -9, 2, 1], ![-1, 2, 9, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative104_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative104Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative104_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative104Code
        oneTwoTwoUpgradeRepresentative104Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 104. -/
def oneTwoTwoUpgradeRepresentative104 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative104Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative104_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative104Witnesses
  checked := oneTwoTwoUpgradeRepresentative104_checked

/-- Escalation code for representative 105. -/
def oneTwoTwoUpgradeRepresentative105Code : OneTwoTwoUpgradeCode :=
  (9, 7, 9)

/-- Finite witness vectors for representative 105. -/
def oneTwoTwoUpgradeRepresentative105Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![-2, 0, -2, 1], ![-2, 0, 2, 1], ![-2, 2, 2, 1], ![0, 0, -4, 1], ![-2, 4, -2, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative105_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative105Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative105_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative105Code
        oneTwoTwoUpgradeRepresentative105Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 105. -/
def oneTwoTwoUpgradeRepresentative105 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative105Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative105_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative105Witnesses
  checked := oneTwoTwoUpgradeRepresentative105_checked

/-- Escalation code for representative 106. -/
def oneTwoTwoUpgradeRepresentative106Code : OneTwoTwoUpgradeCode :=
  (9, 7, 10)

/-- Finite witness vectors for representative 106. -/
def oneTwoTwoUpgradeRepresentative106Witnesses : Fin 16 → (Fin 4 → ℤ) :=
  ![![-2, 1, -2, 1], ![-1, 1, -3, 1], ![-2, 0, -4, 1], ![-2, 2, -4, 1], ![-1, 0, -5, 1],
    ![-2, 0, 4, 1], ![-2, 2, 4, 1], ![-1, 4, 3, 1], ![-1, 1, 5, 1], ![-2, 4, 4, 1],
    ![-1, 3, 5, 1], ![-2, 1, 6, 1], ![-2, 7, -2, 1], ![-2, 3, 6, 1], ![-2, 6, 4, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative106_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative106Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative106_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative106Code
        oneTwoTwoUpgradeRepresentative106Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 106. -/
def oneTwoTwoUpgradeRepresentative106 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative106Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative106_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative106Witnesses
  checked := oneTwoTwoUpgradeRepresentative106_checked

/-- Escalation code for representative 107. -/
def oneTwoTwoUpgradeRepresentative107Code : OneTwoTwoUpgradeCode :=
  (9, 7, 11)

/-- Finite witness vectors for representative 107. -/
def oneTwoTwoUpgradeRepresentative107Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative107_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative107Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative107_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative107Code
        oneTwoTwoUpgradeRepresentative107Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 107. -/
def oneTwoTwoUpgradeRepresentative107 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative107Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative107_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative107Witnesses
  checked := oneTwoTwoUpgradeRepresentative107_checked

/-- Escalation code for representative 108. -/
def oneTwoTwoUpgradeRepresentative108Code : OneTwoTwoUpgradeCode :=
  (9, 8, 8)

/-- Finite witness vectors for representative 108. -/
def oneTwoTwoUpgradeRepresentative108Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![-2, -1, 1, 1], ![-2, -2, -2, 1], ![-2, 2, 2, 1], ![-2, 0, -4, 1], ![-2, 0, 4, 1],
    ![-1, -3, -4, 1], ![-1, -2, -5, 1], ![-2, -3, -5, 1], ![-1, -1, -6, 1],
    ![-2, 2, -6, 1], ![-2, -2, 6, 1], ![-2, -1, -7, 1], ![-2, -5, 5, 1], ![-2, 1, 7, 1],
    ![-1, 2, 7, 1], ![-1, 1, -8, 1], ![-2, -6, -6, 1], ![-1, 1, 8, 1], ![-2, -4, -8, 1],
    ![-2, 1, -9, 1], ![-2, -4, 8, 1], ![-2, -1, 9, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative108_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative108Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative108_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative108Code
        oneTwoTwoUpgradeRepresentative108Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 108. -/
def oneTwoTwoUpgradeRepresentative108 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative108Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative108_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative108Witnesses
  checked := oneTwoTwoUpgradeRepresentative108_checked

/-- Escalation code for representative 109. -/
def oneTwoTwoUpgradeRepresentative109Code : OneTwoTwoUpgradeCode :=
  (9, 8, 9)

/-- Finite witness vectors for representative 109. -/
def oneTwoTwoUpgradeRepresentative109Witnesses : Fin 20 → (Fin 4 → ℤ) :=
  ![![-2, 0, -2, 1], ![-2, 0, 2, 1], ![-1, -3, -2, 1], ![-2, -4, 0, 1], ![-2, 4, 0, 1],
    ![-1, 1, 4, 1], ![-2, -4, -4, 1], ![-2, 0, -6, 1], ![-2, -4, 4, 1], ![-2, 4, 4, 1],
    ![-2, 0, 6, 1], ![-1, -7, 0, 1], ![-1, -3, 6, 1], ![1, -3, 6, 1], ![-1, 1, -8, 1],
    ![-2, -8, -2, 1], ![-2, -8, 2, 1], ![-2, -4, -8, 1], ![-2, 4, -8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative109_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative109Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative109_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative109Code
        oneTwoTwoUpgradeRepresentative109Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 109. -/
def oneTwoTwoUpgradeRepresentative109 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative109Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative109_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative109Witnesses
  checked := oneTwoTwoUpgradeRepresentative109_checked

/-- Escalation code for representative 110. -/
def oneTwoTwoUpgradeRepresentative110Code : OneTwoTwoUpgradeCode :=
  (9, 8, 10)

/-- Finite witness vectors for representative 110. -/
def oneTwoTwoUpgradeRepresentative110Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![-2, 1, -3, 1], ![-2, 0, -4, 1], ![-2, -1, 3, 1], ![-2, -1, -5, 1],
    ![-2, 0, 4, 1], ![0, 3, 3, 1], ![-2, -2, -6, 1], ![-2, 1, 5, 1], ![-1, 2, 5, 1],
    ![-1, -2, -7, 1], ![-2, -3, -7, 1], ![-2, 2, 6, 1], ![-1, 1, -8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative110_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative110Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative110_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative110Code
        oneTwoTwoUpgradeRepresentative110Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 110. -/
def oneTwoTwoUpgradeRepresentative110 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative110Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative110_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative110Witnesses
  checked := oneTwoTwoUpgradeRepresentative110_checked

/-- Escalation code for representative 111. -/
def oneTwoTwoUpgradeRepresentative111Code : OneTwoTwoUpgradeCode :=
  (9, 8, 11)

/-- Finite witness vectors for representative 111. -/
def oneTwoTwoUpgradeRepresentative111Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![-2, -2, -1, 1], ![-2, -2, 1, 1], ![-1, 1, 2, 1], ![-2, -4, 0, 1], ![-2, -2, 3, 1],
    ![-2, -4, 2, 1], ![-2, 4, 2, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative111_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative111Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative111_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative111Code
        oneTwoTwoUpgradeRepresentative111Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 111. -/
def oneTwoTwoUpgradeRepresentative111 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative111Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative111_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative111Witnesses
  checked := oneTwoTwoUpgradeRepresentative111_checked

/-- Escalation code for representative 112. -/
def oneTwoTwoUpgradeRepresentative112Code : OneTwoTwoUpgradeCode :=
  (9, 9, 9)

/-- Finite witness vectors for representative 112. -/
def oneTwoTwoUpgradeRepresentative112Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![-2, 0, -2, 1], ![-2, 0, 2, 1], ![0, -2, 2, 1], ![-2, -2, -4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative112_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative112Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative112_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative112Code
        oneTwoTwoUpgradeRepresentative112Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 112. -/
def oneTwoTwoUpgradeRepresentative112 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative112Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative112_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative112Witnesses
  checked := oneTwoTwoUpgradeRepresentative112_checked

/-- Escalation code for representative 113. -/
def oneTwoTwoUpgradeRepresentative113Code : OneTwoTwoUpgradeCode :=
  (9, 9, 10)

/-- Finite witness vectors for representative 113. -/
def oneTwoTwoUpgradeRepresentative113Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![-2, -2, 0, 1], ![-2, 2, 0, 1], ![-2, 0, -4, 1], ![-1, 0, 3, 1], ![-1, 0, -5, 1],
    ![-2, 0, 4, 1], ![-1, -4, 3, 1], ![-2, 4, -4, 1], ![-2, -4, 4, 1], ![-1, 4, -5, 1],
    ![-2, 4, 4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative113_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative113Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative113_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative113Code
        oneTwoTwoUpgradeRepresentative113Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 113. -/
def oneTwoTwoUpgradeRepresentative113 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative113Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative113_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative113Witnesses
  checked := oneTwoTwoUpgradeRepresentative113_checked

/-- Escalation code for representative 114. -/
def oneTwoTwoUpgradeRepresentative114Code : OneTwoTwoUpgradeCode :=
  (9, 9, 11)

/-- Finite witness vectors for representative 114. -/
def oneTwoTwoUpgradeRepresentative114Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, -2, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative114_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative114Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative114_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative114Code
        oneTwoTwoUpgradeRepresentative114Witnesses =
      true :=
  by decide +kernel

end Freely290
