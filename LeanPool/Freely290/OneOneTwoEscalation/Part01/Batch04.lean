/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch01
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch03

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

/-- Finite witness vectors for representative 122. -/
def oneOneTwoUpgradeRepresentative122Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -4, 1], ![0, -2, 4, 1], ![4, 2, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative122_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative122Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative122_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative122Code
        oneOneTwoUpgradeRepresentative122Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 122. -/
def oneOneTwoUpgradeRepresentative122 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative122Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative122_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative122Witnesses
  checked := oneOneTwoUpgradeRepresentative122_checked

/-- Escalation code for representative 123. -/
def oneOneTwoUpgradeRepresentative123Code : OneOneTwoUpgradeCode :=
  (8, 13, 13)

/-- Finite witness vectors for representative 123. -/
def oneOneTwoUpgradeRepresentative123Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![0, -3, -3, 1], ![0, 1, -3, 1], ![0, 3, 1, 1], ![1, -2, -6, 1], ![0, 5, -3, 1],
    ![2, 6, -2, 1], ![0, -2, -8, 1], ![0, 8, 0, 1], ![1, -3, -9, 1], ![0, -2, 8, 1],
    ![0, 10, 0, 1], ![0, 6, -8, 1], ![0, 4, 8, 1], ![2, 8, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative123_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative123Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative123_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative123Code
        oneOneTwoUpgradeRepresentative123Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 123. -/
def oneOneTwoUpgradeRepresentative123 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative123Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative123_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative123Witnesses
  checked := oneOneTwoUpgradeRepresentative123_checked

/-- Escalation code for representative 124. -/
def oneOneTwoUpgradeRepresentative124Code : OneOneTwoUpgradeCode :=
  (8, 13, 14)

/-- Finite witness vectors for representative 124. -/
def oneOneTwoUpgradeRepresentative124Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative124_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative124Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative124_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative124Code
        oneOneTwoUpgradeRepresentative124Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 124. -/
def oneOneTwoUpgradeRepresentative124 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative124Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative124_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative124Witnesses
  checked := oneOneTwoUpgradeRepresentative124_checked

/-- Escalation code for representative 125. -/
def oneOneTwoUpgradeRepresentative125Code : OneOneTwoUpgradeCode :=
  (8, 13, 15)

/-- Finite witness vectors for representative 125. -/
def oneOneTwoUpgradeRepresentative125Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -3, -5, 1], ![0, 1, -5, 1], ![2, 0, -6, 1], ![1, 5, 1, 1],
    ![0, -2, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative125_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative125Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative125_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative125Code
        oneOneTwoUpgradeRepresentative125Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 125. -/
def oneOneTwoUpgradeRepresentative125 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative125Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative125_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative125Witnesses
  checked := oneOneTwoUpgradeRepresentative125_checked

/-- Escalation code for representative 126. -/
def oneOneTwoUpgradeRepresentative126Code : OneOneTwoUpgradeCode :=
  (8, 13, 16)

/-- Finite witness vectors for representative 126. -/
def oneOneTwoUpgradeRepresentative126Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative126_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative126Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative126_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative126Code
        oneOneTwoUpgradeRepresentative126Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 126. -/
def oneOneTwoUpgradeRepresentative126 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative126Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative126_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative126Witnesses
  checked := oneOneTwoUpgradeRepresentative126_checked

/-- Escalation code for representative 127. -/
def oneOneTwoUpgradeRepresentative127Code : OneOneTwoUpgradeCode :=
  (8, 14, 10)

/-- Finite witness vectors for representative 127. -/
def oneOneTwoUpgradeRepresentative127Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative127_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative127Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative127_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative127Code
        oneOneTwoUpgradeRepresentative127Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 127. -/
def oneOneTwoUpgradeRepresentative127 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative127Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative127_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative127Witnesses
  checked := oneOneTwoUpgradeRepresentative127_checked

/-- Escalation code for representative 128. -/
def oneOneTwoUpgradeRepresentative128Code : OneOneTwoUpgradeCode :=
  (8, 14, 11)

/-- Finite witness vectors for representative 128. -/
def oneOneTwoUpgradeRepresentative128Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, -2, 2, 1], ![0, -3, -4, 1], ![1, -1, 4, 1], ![1, 2, -4, 1], ![2, 3, -4, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative128_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative128Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative128_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative128Code
        oneOneTwoUpgradeRepresentative128Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 128. -/
def oneOneTwoUpgradeRepresentative128 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative128Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative128_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative128Witnesses
  checked := oneOneTwoUpgradeRepresentative128_checked

/-- Escalation code for representative 129. -/
def oneOneTwoUpgradeRepresentative129Code : OneOneTwoUpgradeCode :=
  (8, 14, 12)

/-- Finite witness vectors for representative 129. -/
def oneOneTwoUpgradeRepresentative129Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, -3, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative129_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative129Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative129_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative129Code
        oneOneTwoUpgradeRepresentative129Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 129. -/
def oneOneTwoUpgradeRepresentative129 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative129Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative129_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative129Witnesses
  checked := oneOneTwoUpgradeRepresentative129_checked

/-- Escalation code for representative 130. -/
def oneOneTwoUpgradeRepresentative130Code : OneOneTwoUpgradeCode :=
  (8, 14, 13)

/-- Finite witness vectors for representative 130. -/
def oneOneTwoUpgradeRepresentative130Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative130_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative130Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative130_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative130Code
        oneOneTwoUpgradeRepresentative130Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 130. -/
def oneOneTwoUpgradeRepresentative130 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative130Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative130_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative130Witnesses
  checked := oneOneTwoUpgradeRepresentative130_checked

/-- Escalation code for representative 131. -/
def oneOneTwoUpgradeRepresentative131Code : OneOneTwoUpgradeCode :=
  (9, 9, 10)

/-- Finite witness vectors for representative 131. -/
def oneOneTwoUpgradeRepresentative131Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![-1, -1, 1, 1], ![-1, -1, 3, 1], ![-1, 3, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative131_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative131Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative131_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative131Code
        oneOneTwoUpgradeRepresentative131Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 131. -/
def oneOneTwoUpgradeRepresentative131 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative131Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative131_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative131Witnesses
  checked := oneOneTwoUpgradeRepresentative131_checked

/-- Escalation code for representative 132. -/
def oneOneTwoUpgradeRepresentative132Code : OneOneTwoUpgradeCode :=
  (9, 9, 11)

/-- Finite witness vectors for representative 132. -/
def oneOneTwoUpgradeRepresentative132Witnesses : Fin 48 → (Fin 4 → ℤ) :=
  ![![-1, 0, -1, 1], ![0, 3, -1, 1], ![1, 2, 3, 1], ![-1, 6, -1, 1], ![-1, -1, -6, 1],
    ![-1, 1, 6, 1], ![1, 3, 6, 1], ![-1, 2, 7, 1], ![-1, 4, 7, 1], ![0, 2, 8, 1],
    ![-1, 2, -9, 1], ![-1, 4, -9, 1], ![-1, 1, -10, 1], ![-1, -1, 10, 1], ![-1, 3, 10, 1],
    ![0, 10, -8, 1], ![0, 1, 11, 1], ![-1, 7, 10, 1], ![-1, 9, -10, 1], ![0, 12, 8, 1],
    ![-1, 12, -9, 1], ![1, 2, -13, 1], ![-1, 11, 10, 1], ![0, 17, -5, 1],
    ![-1, 13, -10, 1], ![-1, 17, 6, 1], ![1, 5, -14, 1], ![2, 9, -13, 1], ![0, 13, 11, 1],
    ![-1, 0, 15, 1], ![0, 3, 15, 1], ![0, 0, -16, 1], ![-1, 6, 15, 1], ![-1, 22, -1, 1],
    ![-1, 8, 15, 1], ![-1, 0, -17, 1], ![0, 3, -17, 1], ![-1, 20, -9, 1],
    ![-1, 6, -17, 1], ![-1, 24, -1, 1], ![-1, 8, -17, 1], ![1, 23, 6, 1],
    ![-1, 21, -10, 1], ![-1, 14, 15, 1], ![0, 11, -17, 1], ![0, 14, -16, 1],
    ![0, 21, 11, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative132_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative132Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative132_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative132Code
        oneOneTwoUpgradeRepresentative132Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 132. -/
def oneOneTwoUpgradeRepresentative132 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative132Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative132_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative132Witnesses
  checked := oneOneTwoUpgradeRepresentative132_checked

/-- Escalation code for representative 133. -/
def oneOneTwoUpgradeRepresentative133Code : OneOneTwoUpgradeCode :=
  (9, 9, 12)

/-- Finite witness vectors for representative 133. -/
def oneOneTwoUpgradeRepresentative133Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, 2, 0, 1], ![0, 2, -4, 1], ![0, 2, 4, 1], ![0, 4, 4, 1],
    ![0, 8, 0, 1], ![2, 6, 4, 1], ![0, 0, -8, 1], ![2, 2, -8, 1], ![0, 0, 8, 1],
    ![0, 6, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative133_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative133Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative133_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative133Code
        oneOneTwoUpgradeRepresentative133Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 133. -/
def oneOneTwoUpgradeRepresentative133 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative133Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative133_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative133Witnesses
  checked := oneOneTwoUpgradeRepresentative133_checked

/-- Escalation code for representative 134. -/
def oneOneTwoUpgradeRepresentative134Code : OneOneTwoUpgradeCode :=
  (9, 9, 13)

/-- Finite witness vectors for representative 134. -/
def oneOneTwoUpgradeRepresentative134Witnesses : Fin 44 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![-1, 1, 2, 1], ![-1, 4, -3, 1], ![-1, 5, 2, 1], ![-1, 0, 5, 1],
    ![0, 1, -7, 1], ![1, 1, 6, 1], ![-1, 6, 5, 1], ![-1, 10, -3, 1], ![-1, 8, 5, 1],
    ![0, 2, 8, 1], ![-1, 12, -3, 1], ![0, 1, 9, 1], ![-1, 0, -11, 1], ![0, 3, -11, 1],
    ![1, 6, 9, 1], ![-1, 6, -11, 1], ![0, 7, -11, 1], ![-1, 8, -11, 1], ![1, 14, -7, 1],
    ![0, 12, 8, 1], ![-1, 17, 2, 1], ![-1, 1, -14, 1], ![-1, 18, -3, 1], ![-1, 2, 13, 1],
    ![-1, 4, 13, 1], ![1, 2, -15, 1], ![-1, -1, 14, 1], ![-1, 3, 14, 1], ![0, 0, -16, 1],
    ![1, 16, 9, 1], ![-1, 7, 14, 1], ![0, 6, -16, 1], ![0, 22, 0, 1], ![-1, 12, 13, 1],
    ![0, 0, 16, 1], ![-1, 11, 14, 1], ![-1, -1, -18, 1], ![-1, 3, -18, 1], ![0, 24, 0, 1],
    ![0, 8, 16, 1], ![-1, 7, -18, 1], ![-1, 2, -19, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative134_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative134Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative134_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative134Code
        oneOneTwoUpgradeRepresentative134Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 134. -/
def oneOneTwoUpgradeRepresentative134 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative134Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative134_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative134Witnesses
  checked := oneOneTwoUpgradeRepresentative134_checked

/-- Escalation code for representative 135. -/
def oneOneTwoUpgradeRepresentative135Code : OneOneTwoUpgradeCode :=
  (9, 9, 14)

/-- Finite witness vectors for representative 135. -/
def oneOneTwoUpgradeRepresentative135Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![-1, 1, -1, 1], ![0, 0, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative135_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative135Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative135_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative135Code
        oneOneTwoUpgradeRepresentative135Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 135. -/
def oneOneTwoUpgradeRepresentative135 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative135Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative135_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative135Witnesses
  checked := oneOneTwoUpgradeRepresentative135_checked

/-- Escalation code for representative 136. -/
def oneOneTwoUpgradeRepresentative136Code : OneOneTwoUpgradeCode :=
  (9, 9, 15)

/-- Finite witness vectors for representative 136. -/
def oneOneTwoUpgradeRepresentative136Witnesses : Fin 36 → (Fin 4 → ℤ) :=
  ![![-1, 1, -2, 1], ![-1, -1, 2, 1], ![-1, 0, 3, 1], ![-1, 4, -5, 1], ![1, 7, -2, 1],
    ![-1, 6, 3, 1], ![-1, 9, -2, 1], ![-1, 8, 3, 1], ![1, 2, -9, 1], ![-1, 10, -5, 1],
    ![-1, 11, 2, 1], ![0, 2, 8, 1], ![-1, 12, -5, 1], ![0, 10, -8, 1], ![0, 14, 0, 1],
    ![1, 10, -9, 1], ![-1, 14, 3, 1], ![-1, 0, -13, 1], ![0, 3, -13, 1], ![-1, 2, 11, 1],
    ![-1, -1, -14, 1], ![-1, 3, -14, 1], ![-1, 8, -13, 1], ![1, 17, -6, 1],
    ![-1, 7, -14, 1], ![1, 19, -2, 1], ![-1, 10, 11, 1], ![0, 0, -16, 1], ![0, 18, -8, 1],
    ![-1, 1, 14, 1], ![-1, 21, -2, 1], ![-1, 5, 14, 1], ![0, 8, -16, 1], ![0, 1, 15, 1],
    ![1, 6, -17, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative136_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative136Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative136_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative136Code
        oneOneTwoUpgradeRepresentative136Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 136. -/
def oneOneTwoUpgradeRepresentative136 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative136Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative136_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative136Witnesses
  checked := oneOneTwoUpgradeRepresentative136_checked

/-- Escalation code for representative 137. -/
def oneOneTwoUpgradeRepresentative137Code : OneOneTwoUpgradeCode :=
  (9, 9, 16)

/-- Finite witness vectors for representative 137. -/
def oneOneTwoUpgradeRepresentative137Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 2, 1, 1], ![0, 4, 1, 1], ![0, 6, -3, 1], ![0, 2, -7, 1],
    ![0, 0, 5, 1], ![2, 2, 5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative137_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative137Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative137_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative137Code
        oneOneTwoUpgradeRepresentative137Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 137. -/
def oneOneTwoUpgradeRepresentative137 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative137Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative137_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative137Witnesses
  checked := oneOneTwoUpgradeRepresentative137_checked

/-- Escalation code for representative 138. -/
def oneOneTwoUpgradeRepresentative138Code : OneOneTwoUpgradeCode :=
  (9, 9, 17)

/-- Finite witness vectors for representative 138. -/
def oneOneTwoUpgradeRepresentative138Witnesses : Fin 24 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, 2, 1, 1], ![-1, 1, -6, 1], ![-1, 0, -7, 1], ![-1, 5, -6, 1],
    ![0, 2, -8, 1], ![-1, 6, -7, 1], ![-1, -1, 6, 1], ![-1, -1, -10, 1], ![-1, 3, -10, 1],
    ![2, 8, -8, 1], ![-1, 7, 6, 1], ![-1, 7, -10, 1], ![0, 4, 8, 1], ![-1, 0, 9, 1],
    ![0, 3, 9, 1], ![-1, 11, 6, 1], ![-1, 1, 10, 1], ![0, 7, 9, 1], ![-1, 5, 10, 1],
    ![0, 17, -3, 1], ![-1, 16, -7, 1], ![-1, 2, -15, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative138_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative138Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative138_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative138Code
        oneOneTwoUpgradeRepresentative138Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 138. -/
def oneOneTwoUpgradeRepresentative138 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative138Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative138_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative138Witnesses
  checked := oneOneTwoUpgradeRepresentative138_checked

/-- Escalation code for representative 139. -/
def oneOneTwoUpgradeRepresentative139Code : OneOneTwoUpgradeCode :=
  (9, 9, 18)

/-- Finite witness vectors for representative 139. -/
def oneOneTwoUpgradeRepresentative139Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative139_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative139Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative139_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative139Code
        oneOneTwoUpgradeRepresentative139Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 139. -/
def oneOneTwoUpgradeRepresentative139 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative139Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative139_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative139Witnesses
  checked := oneOneTwoUpgradeRepresentative139_checked

/-- Escalation code for representative 140. -/
def oneOneTwoUpgradeRepresentative140Code : OneOneTwoUpgradeCode :=
  (9, 9, 19)

/-- Finite witness vectors for representative 140. -/
def oneOneTwoUpgradeRepresentative140Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![-1, 2, -1, 1], ![-1, -1, -6, 1], ![-1, 3, -6, 1], ![0, 1, 3, 1], ![0, 2, -8, 1],
    ![-1, 0, -9, 1], ![0, 3, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative140_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative140Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative140_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative140Code
        oneOneTwoUpgradeRepresentative140Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 140. -/
def oneOneTwoUpgradeRepresentative140 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative140Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative140_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative140Witnesses
  checked := oneOneTwoUpgradeRepresentative140_checked

/-- Escalation code for representative 141. -/
def oneOneTwoUpgradeRepresentative141Code : OneOneTwoUpgradeCode :=
  (9, 10, 10)

/-- Finite witness vectors for representative 141. -/
def oneOneTwoUpgradeRepresentative141Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, -1, 1, 1], ![0, -1, 3, 1], ![0, 0, 4, 1], ![0, -1, 5, 1], ![2, 6, 1, 1],
    ![2, 0, 6, 1], ![0, -1, 7, 1], ![0, 5, 6, 1], ![0, 0, 8, 1], ![4, 7, 5, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative141_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative141Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative141_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative141Code
        oneOneTwoUpgradeRepresentative141Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 141. -/
def oneOneTwoUpgradeRepresentative141 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative141Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative141_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative141Witnesses
  checked := oneOneTwoUpgradeRepresentative141_checked

/-- Escalation code for representative 142. -/
def oneOneTwoUpgradeRepresentative142Code : OneOneTwoUpgradeCode :=
  (9, 10, 11)

/-- Finite witness vectors for representative 142. -/
def oneOneTwoUpgradeRepresentative142Witnesses : Fin 43 → (Fin 4 → ℤ) :=
  ![![-1, -1, 1, 1], ![0, 2, -2, 1], ![-1, 3, -3, 1], ![-1, 1, -5, 1], ![-1, 2, 5, 1],
    ![0, 7, 2, 1], ![0, 3, 6, 1], ![1, 1, 7, 1], ![-1, 9, 3, 1], ![-1, 5, 7, 1],
    ![-1, 7, -7, 1], ![0, 5, 8, 1], ![-1, 5, -9, 1], ![-1, 11, 5, 1], ![-1, 6, 9, 1],
    ![-1, 2, -11, 1], ![-1, 1, 11, 1], ![-1, 15, 1, 1], ![1, 6, -11, 1], ![-1, 16, -1, 1],
    ![0, 10, -10, 1], ![0, 15, -6, 1], ![-1, 4, -13, 1], ![-1, 3, 13, 1],
    ![-1, 11, -11, 1], ![3, 11, -11, 1], ![0, 2, 14, 1], ![-1, -1, -15, 1],
    ![0, 7, -14, 1], ![-1, 0, 15, 1], ![-1, 10, 13, 1], ![0, 0, -16, 1], ![1, 19, -7, 1],
    ![0, 0, 16, 1], ![2, 5, -16, 1], ![-1, 0, -17, 1], ![1, 9, 15, 1], ![-1, -1, 17, 1],
    ![-1, 18, -11, 1], ![0, 21, -8, 1], ![-1, 22, -7, 1], ![-1, 21, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative142_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative142Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative142_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative142Code
        oneOneTwoUpgradeRepresentative142Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 142. -/
def oneOneTwoUpgradeRepresentative142 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative142Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative142_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative142Witnesses
  checked := oneOneTwoUpgradeRepresentative142_checked

/-- Escalation code for representative 143. -/
def oneOneTwoUpgradeRepresentative143Code : OneOneTwoUpgradeCode :=
  (9, 10, 12)

/-- Finite witness vectors for representative 143. -/
def oneOneTwoUpgradeRepresentative143Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 2, 1], ![0, 4, -2, 1], ![2, 0, 4, 1], ![0, 1, -6, 1],
    ![0, 5, 4, 1], ![2, 1, 6, 1], ![0, 0, -8, 1], ![0, 8, 4, 1], ![0, 0, 8, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative143_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative143Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative143_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative143Code
        oneOneTwoUpgradeRepresentative143Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 143. -/
def oneOneTwoUpgradeRepresentative143 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative143Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative143_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative143Witnesses
  checked := oneOneTwoUpgradeRepresentative143_checked

/-- Escalation code for representative 144. -/
def oneOneTwoUpgradeRepresentative144Code : OneOneTwoUpgradeCode :=
  (9, 10, 13)

/-- Finite witness vectors for representative 144. -/
def oneOneTwoUpgradeRepresentative144Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![-1, 3, -1, 1], ![-1, -1, -5, 1], ![-1, 5, -3, 1], ![-1, 0, 5, 1],
    ![-1, 1, -7, 1], ![-1, 7, 3, 1], ![-1, 9, 1, 1], ![-1, 2, 7, 1], ![-1, 2, -9, 1],
    ![0, 7, 6, 1], ![1, 6, 7, 1], ![-1, 1, 9, 1], ![-1, 0, -11, 1], ![0, 6, -10, 1],
    ![0, 2, 10, 1], ![-1, 12, -7, 1], ![-1, -1, 11, 1], ![-1, 11, -9, 1],
    ![-1, 15, -5, 1], ![1, 3, -13, 1], ![2, 1, 12, 1], ![-1, 6, -13, 1], ![-1, 7, -13, 1],
    ![0, 11, 10, 1], ![1, 13, 9, 1], ![-1, 5, 13, 1], ![-1, 4, -15, 1], ![1, 5, -15, 1],
    ![-1, 8, 13, 1], ![0, 10, -14, 1], ![-1, 18, 7, 1], ![-1, 3, 15, 1], ![-1, 17, 9, 1],
    ![-1, 3, -17, 1], ![0, 0, 16, 1], ![-1, 22, 3, 1], ![0, -1, -18, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative144_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative144Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative144_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative144Code
        oneOneTwoUpgradeRepresentative144Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 144. -/
def oneOneTwoUpgradeRepresentative144 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative144Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative144_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative144Witnesses
  checked := oneOneTwoUpgradeRepresentative144_checked

/-- Escalation code for representative 145. -/
def oneOneTwoUpgradeRepresentative145Code : OneOneTwoUpgradeCode :=
  (9, 10, 14)

/-- Finite witness vectors for representative 145. -/
def oneOneTwoUpgradeRepresentative145Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![2, 3, 1, 1], ![0, 0, 4, 1], ![2, 5, 2, 1],
    ![0, 2, 5, 1], ![0, 0, 6, 1], ![2, 8, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative145_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative145Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative145_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative145Code
        oneOneTwoUpgradeRepresentative145Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 145. -/
def oneOneTwoUpgradeRepresentative145 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative145Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative145_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative145Witnesses
  checked := oneOneTwoUpgradeRepresentative145_checked

/-- Escalation code for representative 146. -/
def oneOneTwoUpgradeRepresentative146Code : OneOneTwoUpgradeCode :=
  (9, 10, 15)

/-- Finite witness vectors for representative 146. -/
def oneOneTwoUpgradeRepresentative146Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![-1, -1, -3, 1], ![-1, 2, 1, 1], ![-1, 0, 3, 1], ![2, -1, -6, 1], ![-1, 5, -5, 1],
    ![-1, 3, -7, 1], ![0, 6, -6, 1], ![-1, 8, -5, 1], ![-1, 6, 5, 1], ![-1, 4, -9, 1],
    ![-1, 4, 7, 1], ![-1, 12, -1, 1], ![-1, 10, -7, 1], ![0, 5, 8, 1], ![-1, 3, 9, 1],
    ![-1, 6, -11, 1], ![-1, 7, -11, 1], ![-1, 0, -13, 1], ![0, 15, 2, 1], ![0, 6, 10, 1],
    ![0, -1, -14, 1], ![-1, 5, 11, 1], ![0, 1, 12, 1], ![1, 17, -5, 1], ![-1, 2, -15, 1],
    ![-1, -1, 13, 1], ![0, 19, -2, 1], ![0, 0, -16, 1], ![1, 7, -15, 1], ![2, 9, 12, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative146_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative146Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative146_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative146Code
        oneOneTwoUpgradeRepresentative146Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 146. -/
def oneOneTwoUpgradeRepresentative146 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative146Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative146_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative146Witnesses
  checked := oneOneTwoUpgradeRepresentative146_checked

/-- Escalation code for representative 147. -/
def oneOneTwoUpgradeRepresentative147Code : OneOneTwoUpgradeCode :=
  (9, 10, 16)

/-- Finite witness vectors for representative 147. -/
def oneOneTwoUpgradeRepresentative147Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![2, 0, 1, 1], ![2, 1, -5, 1], ![0, 4, -5, 1], ![0, 4, 3, 1],
    ![0, 0, 5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative147_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative147Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative147_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative147Code
        oneOneTwoUpgradeRepresentative147Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 147. -/
def oneOneTwoUpgradeRepresentative147 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative147Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative147_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative147Witnesses
  checked := oneOneTwoUpgradeRepresentative147_checked

/-- Escalation code for representative 148. -/
def oneOneTwoUpgradeRepresentative148Code : OneOneTwoUpgradeCode :=
  (9, 10, 17)

/-- Finite witness vectors for representative 148. -/
def oneOneTwoUpgradeRepresentative148Witnesses : Fin 19 → (Fin 4 → ℤ) :=
  ![![-1, 1, -3, 1], ![1, -1, -5, 1], ![-1, 3, -5, 1], ![-1, 0, -7, 1], ![-1, 7, -1, 1],
    ![1, 4, -7, 1], ![-1, -1, -9, 1], ![-1, 4, 5, 1], ![0, -1, -10, 1], ![-1, -1, 7, 1],
    ![0, 8, -8, 1], ![-1, 12, -3, 1], ![-1, 4, -11, 1], ![0, 1, -12, 1], ![-1, 0, 9, 1],
    ![0, 12, 4, 1], ![-1, 2, -13, 1], ![-1, 9, -11, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative148_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative148Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative148_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative148Code
        oneOneTwoUpgradeRepresentative148Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 148. -/
def oneOneTwoUpgradeRepresentative148 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative148Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative148_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative148Witnesses
  checked := oneOneTwoUpgradeRepresentative148_checked

/-- Escalation code for representative 149. -/
def oneOneTwoUpgradeRepresentative149Code : OneOneTwoUpgradeCode :=
  (9, 10, 18)

/-- Finite witness vectors for representative 149. -/
def oneOneTwoUpgradeRepresentative149Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, -1, 1, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative149_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative149Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative149_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative149Code
        oneOneTwoUpgradeRepresentative149Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 149. -/
def oneOneTwoUpgradeRepresentative149 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative149Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative149_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative149Witnesses
  checked := oneOneTwoUpgradeRepresentative149_checked

/-- Escalation code for representative 150. -/
def oneOneTwoUpgradeRepresentative150Code : OneOneTwoUpgradeCode :=
  (9, 10, 19)

/-- Finite witness vectors for representative 150. -/
def oneOneTwoUpgradeRepresentative150Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![-1, 2, -3, 1], ![0, -1, -6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative150_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative150Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative150_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative150Code
        oneOneTwoUpgradeRepresentative150Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 150. -/
def oneOneTwoUpgradeRepresentative150 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative150Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative150_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative150Witnesses
  checked := oneOneTwoUpgradeRepresentative150_checked

/-- Escalation code for representative 151. -/
def oneOneTwoUpgradeRepresentative151Code : OneOneTwoUpgradeCode :=
  (9, 11, 10)

/-- Finite witness vectors for representative 151. -/
def oneOneTwoUpgradeRepresentative151Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative151_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative151Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative151_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative151Code
        oneOneTwoUpgradeRepresentative151Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 151. -/
def oneOneTwoUpgradeRepresentative151 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative151Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative151_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative151Witnesses
  checked := oneOneTwoUpgradeRepresentative151_checked

/-- Escalation code for representative 152. -/
def oneOneTwoUpgradeRepresentative152Code : OneOneTwoUpgradeCode :=
  (9, 11, 11)

/-- Finite witness vectors for representative 152. -/
def oneOneTwoUpgradeRepresentative152Witnesses : Fin 36 → (Fin 4 → ℤ) :=
  ![![-1, 0, -1, 1], ![-1, -2, 3, 1], ![-1, -1, 4, 1], ![-1, 3, -4, 1], ![1, 6, -1, 1],
    ![-1, 5, 4, 1], ![-1, 8, -1, 1], ![-1, 7, 4, 1], ![1, 1, -8, 1], ![-1, 9, -4, 1],
    ![-1, 10, 3, 1], ![0, 1, 9, 1], ![-1, 11, -4, 1], ![0, 9, -7, 1], ![0, 13, 1, 1],
    ![1, 9, -8, 1], ![-1, 13, 4, 1], ![-1, -1, -12, 1], ![0, 2, -12, 1], ![-1, 1, 12, 1],
    ![-1, -2, -13, 1], ![-1, 2, -13, 1], ![-1, 7, -12, 1], ![1, 16, -5, 1],
    ![-1, 6, -13, 1], ![1, 18, -1, 1], ![-1, 9, 12, 1], ![0, -1, -15, 1], ![0, 17, -7, 1],
    ![-1, 0, 15, 1], ![-1, 20, -1, 1], ![-1, 4, 15, 1], ![0, 7, -15, 1], ![0, 0, 16, 1],
    ![1, 5, -16, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative152_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative152Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative152_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative152Code
        oneOneTwoUpgradeRepresentative152Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 152. -/
def oneOneTwoUpgradeRepresentative152 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative152Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative152_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative152Witnesses
  checked := oneOneTwoUpgradeRepresentative152_checked

/-- Escalation code for representative 153. -/
def oneOneTwoUpgradeRepresentative153Code : OneOneTwoUpgradeCode :=
  (9, 11, 12)

/-- Finite witness vectors for representative 153. -/
def oneOneTwoUpgradeRepresentative153Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![-1, 1, 2, 1], ![-1, 3, 2, 1], ![-1, 5, -2, 1], ![-1, 1, -6, 1],
    ![-1, -1, 6, 1], ![0, 2, 6, 1], ![0, 0, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative153_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative153Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative153_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative153Code
        oneOneTwoUpgradeRepresentative153Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 153. -/
def oneOneTwoUpgradeRepresentative153 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative153Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative153_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative153Witnesses
  checked := oneOneTwoUpgradeRepresentative153_checked

/-- Escalation code for representative 154. -/
def oneOneTwoUpgradeRepresentative154Code : OneOneTwoUpgradeCode :=
  (9, 11, 13)

/-- Finite witness vectors for representative 154. -/
def oneOneTwoUpgradeRepresentative154Witnesses : Fin 32 → (Fin 4 → ℤ) :=
  ![![-1, -2, 1, 1], ![-1, -1, -4, 1], ![0, -1, -5, 1], ![-1, 1, 4, 1], ![-1, 0, 5, 1],
    ![0, 5, -5, 1], ![-1, 4, 5, 1], ![0, 7, -5, 1], ![1, 3, -8, 1], ![-1, 10, 1, 1],
    ![-1, 8, 5, 1], ![1, 3, 8, 1], ![0, 11, 3, 1], ![-1, 0, -11, 1], ![1, 2, -11, 1],
    ![-1, 4, -11, 1], ![-1, 1, -12, 1], ![-1, 3, -12, 1], ![1, 8, 9, 1], ![-1, 8, -11, 1],
    ![-1, -1, 12, 1], ![0, 2, 12, 1], ![0, 7, 11, 1], ![-1, 5, 12, 1], ![-1, 16, 5, 1],
    ![-1, -2, -15, 1], ![-1, 2, -15, 1], ![2, 16, -8, 1], ![2, 11, 11, 1],
    ![-1, 6, -15, 1], ![-1, 19, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative154_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative154Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative154_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative154Code
        oneOneTwoUpgradeRepresentative154Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 154. -/
def oneOneTwoUpgradeRepresentative154 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative154Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative154_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative154Witnesses
  checked := oneOneTwoUpgradeRepresentative154_checked

/-- Escalation code for representative 155. -/
def oneOneTwoUpgradeRepresentative155Code : OneOneTwoUpgradeCode :=
  (9, 11, 14)

/-- Finite witness vectors for representative 155. -/
def oneOneTwoUpgradeRepresentative155Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative155_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative155Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative155_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative155Code
        oneOneTwoUpgradeRepresentative155Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 155. -/
def oneOneTwoUpgradeRepresentative155 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative155Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative155_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative155Witnesses
  checked := oneOneTwoUpgradeRepresentative155_checked

/-- Escalation code for representative 156. -/
def oneOneTwoUpgradeRepresentative156Code : OneOneTwoUpgradeCode :=
  (9, 11, 15)

/-- Finite witness vectors for representative 156. -/
def oneOneTwoUpgradeRepresentative156Witnesses : Fin 24 → (Fin 4 → ℤ) :=
  ![![0, -1, -3, 1], ![-1, 1, -4, 1], ![-1, 0, 3, 1], ![-1, -1, 4, 1], ![-1, 4, 3, 1],
    ![0, 1, 5, 1], ![-1, 5, 4, 1], ![-1, -2, -9, 1], ![-1, -2, 7, 1], ![-1, 2, 7, 1],
    ![2, 7, 5, 1], ![-1, 6, -9, 1], ![-1, 6, 7, 1], ![0, 3, -11, 1], ![-1, -1, -12, 1],
    ![0, 2, -12, 1], ![-1, 10, -9, 1], ![-1, 0, -13, 1], ![0, 6, -12, 1],
    ![-1, 4, -13, 1], ![0, 16, 0, 1], ![-1, 15, 4, 1], ![-1, 1, 12, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative156_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative156Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative156_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative156Code
        oneOneTwoUpgradeRepresentative156Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 156. -/
def oneOneTwoUpgradeRepresentative156 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative156Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative156_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative156Witnesses
  checked := oneOneTwoUpgradeRepresentative156_checked

/-- Escalation code for representative 157. -/
def oneOneTwoUpgradeRepresentative157Code : OneOneTwoUpgradeCode :=
  (9, 11, 16)

/-- Finite witness vectors for representative 157. -/
def oneOneTwoUpgradeRepresentative157Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![-1, 1, -1, 1], ![-1, -1, -5, 1], ![-1, -1, 3, 1], ![0, 2, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative157_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative157Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative157_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative157Code
        oneOneTwoUpgradeRepresentative157Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 157. -/
def oneOneTwoUpgradeRepresentative157 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative157Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative157_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative157Witnesses
  checked := oneOneTwoUpgradeRepresentative157_checked

/-- Escalation code for representative 158. -/
def oneOneTwoUpgradeRepresentative158Code : OneOneTwoUpgradeCode :=
  (9, 11, 17)

/-- Finite witness vectors for representative 158. -/
def oneOneTwoUpgradeRepresentative158Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![-1, -1, -4, 1], ![0, 2, -4, 1], ![0, 4, 0, 1], ![-1, 0, -7, 1], ![-1, 1, 4, 1],
    ![-1, -2, 5, 1], ![-1, 2, 5, 1], ![0, 9, -1, 1], ![2, 3, -9, 1], ![-1, 6, 5, 1],
    ![-1, -2, -11, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative158_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative158Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative158_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative158Code
        oneOneTwoUpgradeRepresentative158Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 158. -/
def oneOneTwoUpgradeRepresentative158 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative158Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative158_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative158Witnesses
  checked := oneOneTwoUpgradeRepresentative158_checked

/-- Escalation code for representative 159. -/
def oneOneTwoUpgradeRepresentative159Code : OneOneTwoUpgradeCode :=
  (9, 11, 18)

/-- Finite witness vectors for representative 159. -/
def oneOneTwoUpgradeRepresentative159Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative159_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative159Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative159_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative159Code
        oneOneTwoUpgradeRepresentative159Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 159. -/
def oneOneTwoUpgradeRepresentative159 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative159Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative159_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative159Witnesses
  checked := oneOneTwoUpgradeRepresentative159_checked

/-- Escalation code for representative 160. -/
def oneOneTwoUpgradeRepresentative160Code : OneOneTwoUpgradeCode :=
  (9, 12, 10)

/-- Finite witness vectors for representative 160. -/
def oneOneTwoUpgradeRepresentative160Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 1, 1], ![0, 0, 4, 1], ![4, 1, 3, 1], ![0, 2, 5, 1],
    ![2, 0, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative160_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative160Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative160_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative160Code
        oneOneTwoUpgradeRepresentative160Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 160. -/
def oneOneTwoUpgradeRepresentative160 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative160Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative160_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative160Witnesses
  checked := oneOneTwoUpgradeRepresentative160_checked

/-- Escalation code for representative 161. -/
def oneOneTwoUpgradeRepresentative161Code : OneOneTwoUpgradeCode :=
  (9, 12, 11)

/-- Finite witness vectors for representative 161. -/
def oneOneTwoUpgradeRepresentative161Witnesses : Fin 27 → (Fin 4 → ℤ) :=
  ![![-1, 0, -1, 1], ![-1, -1, 3, 1], ![0, -1, 4, 1], ![-1, -2, 5, 1], ![-1, 5, -3, 1],
    ![-1, 4, -5, 1], ![-1, 1, -7, 1], ![0, 7, -4, 1], ![-1, 3, 7, 1], ![0, 3, -8, 1],
    ![0, 3, 8, 1], ![-1, 1, 9, 1], ![0, 9, -6, 1], ![-1, 8, 7, 1], ![-1, -2, -11, 1],
    ![-1, 10, -7, 1], ![-1, 8, -9, 1], ![0, -1, -12, 1], ![-1, 4, 11, 1], ![1, 15, -1, 1],
    ![-1, -1, -13, 1], ![-1, 7, 11, 1], ![1, 3, -13, 1], ![1, 2, 13, 1], ![0, 1, -14, 1],
    ![-1, 5, 13, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative161_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative161Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative161_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative161Code
        oneOneTwoUpgradeRepresentative161Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 161. -/
def oneOneTwoUpgradeRepresentative161 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative161Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative161_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative161Witnesses
  checked := oneOneTwoUpgradeRepresentative161_checked

/-- Escalation code for representative 162. -/
def oneOneTwoUpgradeRepresentative162Code : OneOneTwoUpgradeCode :=
  (9, 12, 12)

/-- Finite witness vectors for representative 162. -/
def oneOneTwoUpgradeRepresentative162Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![2, -1, 2, 1], ![2, 0, -4, 1], ![0, 3, -4, 1], ![0, 3, 4, 1],
    ![0, -1, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative162_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative162Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative162_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative162Code
        oneOneTwoUpgradeRepresentative162Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 162. -/
def oneOneTwoUpgradeRepresentative162 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative162Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative162_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative162Witnesses
  checked := oneOneTwoUpgradeRepresentative162_checked

/-- Escalation code for representative 163. -/
def oneOneTwoUpgradeRepresentative163Code : OneOneTwoUpgradeCode :=
  (9, 12, 13)

/-- Finite witness vectors for representative 163. -/
def oneOneTwoUpgradeRepresentative163Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![-1, -1, 1, 1], ![0, -1, -4, 1], ![-1, 1, 3, 1], ![-1, 2, -5, 1], ![-1, 0, 5, 1],
    ![0, 4, 4, 1], ![0, 1, 6, 1], ![-1, -2, 7, 1], ![-1, -2, -9, 1], ![1, 1, -9, 1],
    ![-1, 7, -7, 1], ![-1, 10, 3, 1], ![1, 0, 9, 1], ![-1, 0, -11, 1], ![-1, 4, 9, 1],
    ![-1, 11, 5, 1], ![0, 8, 8, 1], ![-1, 7, 9, 1], ![-1, 2, 11, 1], ![-1, 1, -13, 1],
    ![0, -1, 12, 1], ![0, 7, -12, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative163_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative163Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative163_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative163Code
        oneOneTwoUpgradeRepresentative163Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 163. -/
def oneOneTwoUpgradeRepresentative163 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative163Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative163_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative163Witnesses
  checked := oneOneTwoUpgradeRepresentative163_checked

/-- Escalation code for representative 164. -/
def oneOneTwoUpgradeRepresentative164Code : OneOneTwoUpgradeCode :=
  (9, 12, 14)

/-- Finite witness vectors for representative 164. -/
def oneOneTwoUpgradeRepresentative164Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, -2, 1, 1], ![0, 0, 2, 1], ![2, -2, 3, 1], ![0, 0, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative164_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative164Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative164_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative164Code
        oneOneTwoUpgradeRepresentative164Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 164. -/
def oneOneTwoUpgradeRepresentative164 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative164Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative164_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative164Witnesses
  checked := oneOneTwoUpgradeRepresentative164_checked

/-- Escalation code for representative 165. -/
def oneOneTwoUpgradeRepresentative165Code : OneOneTwoUpgradeCode :=
  (9, 12, 15)

/-- Finite witness vectors for representative 165. -/
def oneOneTwoUpgradeRepresentative165Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![-1, -2, 1, 1], ![-1, 2, -3, 1], ![-1, 0, 3, 1], ![-1, 3, -5, 1], ![0, 6, -2, 1],
    ![-1, 1, 5, 1], ![0, -2, 6, 1], ![-1, -1, -9, 1], ![-1, -1, 7, 1], ![0, -2, -10, 1],
    ![1, 3, 7, 1], ![0, 11, 0, 1], ![-1, 1, -11, 1], ![-1, 11, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative165_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative165Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative165_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative165Code
        oneOneTwoUpgradeRepresentative165Witnesses =
      true :=
  by decide +kernel

end Freely290
