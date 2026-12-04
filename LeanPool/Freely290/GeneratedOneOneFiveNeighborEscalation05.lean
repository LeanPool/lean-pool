/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationCore

/-! # Checked candidate-four extensions 40 through 47
-/


@[expose] public section

namespace Freely290

/-- The checked finite certificate for representative 040. -/
def oneOneFiveNeighborUpgradeRepresentative040 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 2, 10)
  valid := by decide +kernel
  coefficient := 4
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  tail_checked := by decide +kernel
  witnesses := ![![0, 0, 0, 0]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 041. -/
def oneOneFiveNeighborUpgradeRepresentative041 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 3, 3)
  valid := by decide +kernel
  coefficient := 210
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 33], ![0, 1, 0, 23], ![0, 0, 1, 26], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses :=
    ![![2, 0, 0, 1], ![5, -2, 1, 1], ![2, -3, -2, 1], ![6, 0, 0, 3], ![0, -7, -2, 1],
      ![2, -4, -4, 1], ![0, -2, -5, 1], ![0, -6, -5, 1], ![-2, -3, -6, 1], ![10, 0, 0, 5],
      ![0, -10, -5, 1], ![-2, -6, -7, 1], ![15, -6, 3, 3], ![0, 0, 0, 0]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative042WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, 0, 0, 1], ![1, -3, -1, 1], ![0, -4, -2, 1], ![6, 0, 0, 3], ![0, -3, -4, 1],
    ![2, -7, -3, 1], ![1, -3, -5, 1], ![2, -8, -4, 1], ![-2, -5, -6, 1], ![10, 0, 0, 5],
    ![-2, -3, -7, 1], ![-2, -7, -7, 1], ![3, -9, -3, 3], ![1, -9, -7, 1], ![-2, -8, -8, 1],
    ![2, -7, -8, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative042WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![13, -7, -3, 1], ![0, -7, -9, 1], ![14, 0, 0, 7], ![-4, -5, -10, 1], ![-2, -8, -10, 1],
    ![0, -12, -6, 3], ![2, -8, -10, 1], ![-3, -7, -11, 1], ![-2, -9, -11, 1],
    ![-3, -11, -11, 1], ![6, -8, -10, 1], ![-4, -8, -12, 1], ![8, -5, -10, 1],
    ![-2, -11, -12, 1], ![18, 0, 0, 9], ![-4, -7, -13, 1]]

/-- The finite witnesses at indices 32 through 43. -/
def oneOneFiveNeighborUpgradeRepresentative042WitnessPart02 : Fin 12 → (Fin 4 → ℤ) :=
  ![![4, -8, -12, 1], ![9, -15, -9, 1], ![5, -15, -5, 5], ![1, -11, -13, 1], ![-4, -9, -14, 1],
    ![4, -9, -13, 1], ![-6, -13, -14, 1], ![0, -9, -12, 3], ![4, -21, -10, 1],
    ![-3, -7, -15, 1], ![-3, -11, -15, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 042. -/
def oneOneFiveNeighborUpgradeRepresentative042Witnesses : Fin 44 → (Fin 4 → ℤ) :=
  Fin.append
    oneOneFiveNeighborUpgradeRepresentative042WitnessPart00
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative042WitnessPart01
      oneOneFiveNeighborUpgradeRepresentative042WitnessPart02)

theorem oneOneFiveNeighborUpgradeRepresentative042_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (2, 3, 4) 690
      oneOneFiveNeighborUpgradeRepresentative042Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 042. -/
def oneOneFiveNeighborUpgradeRepresentative042 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 3, 4)
  valid := by decide +kernel
  coefficient := 690
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 31], ![0, 1, 0, 21], ![0, 0, 1, 22], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative042Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative042_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative043WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, 0, 0, 1], ![3, -2, -1, 1], ![7, 0, 3, 1], ![6, 0, 0, 3], ![0, -4, -4, 1],
    ![4, -6, -3, 1], ![2, -2, -5, 1], ![2, -6, -5, 1], ![-2, -6, -6, 1], ![10, 0, 0, 5],
    ![0, -4, -7, 1], ![0, -10, -6, 1], ![9, -6, -3, 3], ![-2, -7, -8, 1], ![0, -8, -8, 1],
    ![2, -8, -8, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative043WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![4, -7, -8, 1], ![2, -4, -9, 1], ![14, 0, 0, 7], ![-2, -7, -10, 1], ![3, -10, -9, 1],
    ![21, 0, 9, 3], ![-4, -6, -11, 1], ![6, -10, -9, 1], ![-4, -14, -10, 1],
    ![-4, -12, -11, 1], ![-4, -7, -12, 1], ![-4, -14, -11, 1], ![4, -10, -11, 1],
    ![-2, -12, -12, 1], ![18, 0, 0, 9], ![-5, -10, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative043WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-2, -15, -12, 1], ![-2, -12, -13, 1], ![15, -10, -5, 5], ![11, -18, -7, 1],
    ![-4, -11, -14, 1], ![-2, -16, -13, 1], ![-6, -14, -14, 1], ![0, -12, -12, 3],
    ![-5, -10, -15, 1], ![-5, -12, -15, 1], ![0, -8, -15, 1], ![-4, -18, -14, 1],
    ![4, -20, -12, 1], ![22, 0, 0, 11], ![-2, -8, -16, 1], ![-5, -18, -15, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative043WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![12, -18, -9, 3], ![-6, -16, -16, 1], ![-6, -8, -17, 1], ![-6, -12, -17, 1],
    ![-2, -10, -17, 1], ![2, -15, -16, 1], ![-6, -16, -17, 1], ![6, -8, -16, 1],
    ![-8, -11, -18, 1], ![6, -6, -15, 3], ![-2, -10, -18, 1], ![35, 0, 15, 5],
    ![0, -11, -18, 1], ![-2, -23, -16, 1], ![2, -10, -18, 1], ![26, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 68. -/
def oneOneFiveNeighborUpgradeRepresentative043WitnessPart04 : Fin 5 → (Fin 4 → ℤ) :=
  ![![-5, -14, -19, 1], ![4, -11, -18, 1], ![6, -18, -15, 3], ![21, -14, -7, 7], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 043. -/
def oneOneFiveNeighborUpgradeRepresentative043Witnesses : Fin 69 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative043WitnessPart00
      oneOneFiveNeighborUpgradeRepresentative043WitnessPart01)
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative043WitnessPart02
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative043WitnessPart03
        oneOneFiveNeighborUpgradeRepresentative043WitnessPart04))

theorem oneOneFiveNeighborUpgradeRepresentative043_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (2, 3, 5) 1090
      oneOneFiveNeighborUpgradeRepresentative043Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 043. -/
def oneOneFiveNeighborUpgradeRepresentative043 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 3, 5)
  valid := by decide +kernel
  coefficient := 1090
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 29], ![0, 1, 0, 19], ![0, 0, 1, 18], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative043Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative043_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative044WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, 0, 0, 1], ![0, -1, -2, 1], ![0, -1, -3, 1], ![6, 0, 0, 3], ![2, -3, -4, 1],
    ![-1, -3, -5, 1], ![0, -8, -4, 1], ![-2, -4, -6, 1], ![2, -4, -6, 1], ![10, 0, 0, 5],
    ![-1, -11, -5, 1], ![3, -3, -7, 1], ![0, -3, -6, 3], ![-2, -8, -8, 1], ![2, -7, -8, 1],
    ![-1, -5, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative044WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![4, -8, -8, 1], ![2, -7, -9, 1], ![14, 0, 0, 7], ![-4, -9, -10, 1], ![0, -9, -10, 1],
    ![0, -3, -9, 3], ![-1, -5, -11, 1], ![-1, -9, -11, 1], ![6, -5, -10, 1],
    ![3, -7, -11, 1], ![-2, -8, -12, 1], ![-4, -11, -12, 1], ![4, -11, -11, 1],
    ![-1, -19, -9, 1], ![18, 0, 0, 9], ![-1, -9, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative044WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-1, -11, -13, 1], ![-2, -13, -13, 1], ![0, -5, -10, 5], ![-2, -9, -14, 1],
    ![0, -8, -14, 1], ![-2, -19, -12, 1], ![2, -9, -14, 1], ![6, -9, -12, 3],
    ![4, -8, -14, 1], ![-4, -13, -15, 1], ![0, -11, -15, 1], ![6, -9, -14, 1],
    ![-4, -8, -16, 1], ![22, 0, 0, 11], ![-2, -20, -14, 1], ![-6, -15, -16, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative044WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-3, -9, -15, 3], ![-6, -9, -17, 1], ![0, -15, -16, 1], ![0, -16, -16, 1],
    ![-6, -15, -17, 1], ![-1, -13, -17, 1], ![-6, -17, -17, 1], ![2, -11, -17, 1],
    ![-6, -13, -18, 1], ![0, -24, -12, 3], ![-8, -16, -18, 1], ![0, -5, -15, 5],
    ![-4, -17, -18, 1], ![-4, -24, -16, 1], ![-4, -11, -19, 1], ![26, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative044WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -15, -19, 1], ![-1, -13, -19, 1], ![-6, -12, -18, 3], ![0, -7, -14, 7],
    ![-4, -19, -19, 1], ![0, -17, -19, 1], ![-6, -16, -20, 1], ![-4, -16, -20, 1],
    ![0, -11, -20, 1], ![-6, -19, -20, 1], ![-9, -13, -21, 1], ![6, -12, -18, 3],
    ![10, -13, -18, 1], ![-2, -11, -21, 1], ![-1, -11, -21, 1], ![-1, -29, -17, 1]]

/-- The finite witnesses at indices 80 through 88. -/
def oneOneFiveNeighborUpgradeRepresentative044WitnessPart05 : Fin 9 → (Fin 4 → ℤ) :=
  ![![-2, -17, -21, 1], ![-8, -13, -22, 1], ![-2, -19, -21, 1], ![-10, -17, -22, 1],
    ![30, 0, 0, 15], ![0, -24, -20, 1], ![-10, -20, -22, 1], ![-6, -20, -22, 1],
    ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 044. -/
def oneOneFiveNeighborUpgradeRepresentative044Witnesses : Fin 89 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative044WitnessPart00
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative044WitnessPart01
        oneOneFiveNeighborUpgradeRepresentative044WitnessPart02))
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative044WitnessPart03
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative044WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative044WitnessPart05))

theorem oneOneFiveNeighborUpgradeRepresentative044_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (2, 3, 6) 1410
      oneOneFiveNeighborUpgradeRepresentative044Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 044. -/
def oneOneFiveNeighborUpgradeRepresentative044 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 3, 6)
  valid := by decide +kernel
  coefficient := 1410
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 27], ![0, 1, 0, 17], ![0, 0, 1, 14], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative044Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative044_checked

/-- The checked finite certificate for representative 045. -/
def oneOneFiveNeighborUpgradeRepresentative045 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 3, 7)
  valid := by decide +kernel
  coefficient := 66
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 5], ![0, 1, 0, 3], ![0, 0, 1, 2], ![0, 0, 0, 4]]
  tail_checked := by decide +kernel
  witnesses :=
    ![![2, 0, 0, 1], ![0, -2, -2, 1], ![1, -2, -3, 1], ![6, 0, 0, 3], ![0, 0, 0, 0]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative046WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, 0, 0, 1], ![2, -1, -2, 1], ![1, -3, -3, 1], ![6, 0, 0, 3], ![1, -7, -3, 1],
    ![0, -5, -5, 1], ![0, -7, -5, 1], ![5, -3, -5, 1], ![-2, -8, -6, 1], ![10, 0, 0, 5],
    ![1, -7, -7, 1], ![4, -9, -6, 1], ![6, -3, -6, 3], ![2, -7, -8, 1], ![-3, -7, -9, 1],
    ![-3, -9, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative046WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -16, -4, 1], ![4, -5, -9, 1], ![14, 0, 0, 7], ![-2, -15, -8, 1], ![-3, -5, -11, 1],
    ![3, -9, -9, 3], ![1, -7, -11, 1], ![5, -13, -9, 1], ![-4, -8, -12, 1],
    ![-2, -16, -10, 1], ![-2, -11, -12, 1], ![0, -11, -12, 1], ![-3, -7, -13, 1],
    ![4, -8, -12, 1], ![18, 0, 0, 9], ![-3, -13, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative046WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-6, -8, -14, 1], ![-2, -8, -14, 1], ![10, -5, -10, 5], ![5, -9, -13, 1],
    ![0, -12, -14, 1], ![0, -17, -13, 1], ![-2, -9, -15, 1], ![3, -21, -9, 3],
    ![-2, -13, -15, 1], ![1, -11, -15, 1], ![-4, -8, -16, 1], ![-2, -8, -16, 1],
    ![-2, -17, -15, 1], ![22, 0, 0, 11], ![-6, -16, -16, 1], ![5, -13, -15, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative046WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -15, -15, 3], ![-4, -13, -17, 1], ![2, -15, -16, 1], ![-3, -15, -17, 1],
    ![6, -8, -16, 1], ![-8, -12, -18, 1], ![-4, -12, -18, 1], ![-4, -19, -17, 1],
    ![-6, -16, -18, 1], ![0, -21, -15, 3], ![-2, -16, -18, 1], ![5, -15, -15, 5],
    ![-3, -9, -19, 1], ![-3, -13, -19, 1], ![-8, -21, -18, 1], ![26, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative046WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-3, -17, -19, 1], ![-6, -11, -20, 1], ![15, -9, -15, 3], ![14, -7, -14, 7],
    ![6, -16, -18, 1], ![-3, -21, -19, 1], ![-8, -19, -20, 1], ![-8, -11, -21, 1],
    ![0, -16, -20, 1], ![-2, -19, -20, 1], ![-8, -17, -21, 1], ![-6, -24, -18, 3],
    ![-8, -19, -21, 1], ![0, -13, -21, 1], ![-10, -13, -22, 1], ![-6, -13, -22, 1]]

/-- The finite witnesses at indices 80 through 95. -/
def oneOneFiveNeighborUpgradeRepresentative046WitnessPart05 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -12, -22, 1], ![-3, -21, -21, 1], ![-2, -13, -22, 1], ![14, -25, -15, 1],
    ![30, 0, 0, 15], ![-10, -13, -23, 1], ![-6, -11, -23, 1], ![-10, -17, -23, 1],
    ![4, -24, -20, 1], ![-10, -24, -22, 1], ![-6, -19, -23, 1], ![-10, -21, -23, 1],
    ![12, -11, -20, 1], ![3, -21, -21, 3], ![-8, -16, -24, 1], ![-6, -16, -24, 1]]

/-- The finite witnesses at indices 96 through 111. -/
def oneOneFiveNeighborUpgradeRepresentative046WitnessPart06 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -15, -24, 1], ![-10, -25, -23, 1], ![-2, -15, -24, 1], ![-10, -29, -22, 1],
    ![-11, -13, -25, 1], ![-8, -23, -24, 1], ![12, -27, -18, 3], ![-11, -19, -25, 1],
    ![-4, -15, -25, 1], ![-11, -21, -25, 1], ![-3, -17, -25, 1], ![-2, -24, -24, 1],
    ![34, 0, 0, 17], ![5, -35, -15, 5], ![-8, -35, -21, 1], ![18, -9, -18, 9]]

/-- The finite witnesses at indices 112 through 113. -/
def oneOneFiveNeighborUpgradeRepresentative046WitnessPart07 : Fin 2 → (Fin 4 → ℤ) :=
  ![![-4, -13, -26, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 046. -/
def oneOneFiveNeighborUpgradeRepresentative046Witnesses : Fin 114 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative046WitnessPart00
        oneOneFiveNeighborUpgradeRepresentative046WitnessPart01)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative046WitnessPart02
        oneOneFiveNeighborUpgradeRepresentative046WitnessPart03))
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative046WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative046WitnessPart05)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative046WitnessPart06
        oneOneFiveNeighborUpgradeRepresentative046WitnessPart07))

theorem oneOneFiveNeighborUpgradeRepresentative046_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (2, 3, 8) 1810
      oneOneFiveNeighborUpgradeRepresentative046Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 046. -/
def oneOneFiveNeighborUpgradeRepresentative046 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 3, 8)
  valid := by decide +kernel
  coefficient := 1810
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 23], ![0, 1, 0, 13], ![0, 0, 1, 6], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative046Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative046_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative047WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, 0, 0, 1], ![0, -3, -2, 1], ![0, -4, -3, 1], ![6, 0, 0, 3], ![-1, -2, -5, 1],
    ![-1, -6, -5, 1], ![0, -3, -6, 1], ![-2, -7, -6, 1], ![-1, -4, -7, 1], ![10, 0, 0, 5],
    ![2, -12, -4, 1], ![-2, -7, -8, 1], ![0, -9, -6, 3], ![-2, -4, -9, 1], ![-2, -8, -9, 1],
    ![2, -6, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative047WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -6, -10, 1], ![0, -6, -10, 1], ![14, 0, 0, 7], ![0, -15, -8, 1], ![-1, -6, -11, 1],
    ![0, -12, -9, 3], ![0, -10, -11, 1], ![-4, -7, -12, 1], ![6, -10, -10, 1],
    ![-1, -14, -11, 1], ![-2, -12, -12, 1], ![-5, -8, -13, 1], ![-1, -6, -13, 1],
    ![-5, -12, -13, 1], ![18, 0, 0, 9], ![-6, -7, -14, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative047WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -10, -14, 1], ![-5, -16, -13, 1], ![0, -15, -10, 5], ![2, -7, -14, 1],
    ![-4, -8, -15, 1], ![-1, -18, -13, 1], ![-1, -10, -15, 1], ![-3, -6, -15, 3],
    ![6, -7, -14, 1], ![-4, -8, -16, 1], ![-2, -8, -16, 1], ![4, -10, -15, 1],
    ![-6, -15, -16, 1], ![22, 0, 0, 11], ![-6, -10, -17, 1], ![-5, -12, -17, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative047WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-3, -18, -15, 3], ![2, -15, -16, 1], ![-5, -16, -17, 1], ![6, -8, -16, 1],
    ![-6, -18, -17, 1], ![-8, -14, -18, 1], ![-6, -15, -18, 1], ![-5, -20, -17, 1],
    ![-2, -15, -18, 1], ![0, -9, -18, 3], ![-8, -19, -18, 1], ![0, -20, -15, 5],
    ![-8, -16, -19, 1], ![-1, -12, -19, 1], ![-8, -18, -19, 1], ![26, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative047WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-6, -12, -20, 1], ![-8, -15, -20, 1], ![-6, -21, -18, 3], ![0, -21, -14, 7],
    ![-2, -15, -20, 1], ![0, -20, -19, 1], ![-8, -20, -20, 1], ![-5, -12, -21, 1],
    ![0, -22, -19, 1], ![-5, -16, -21, 1], ![-2, -14, -21, 1], ![-3, -12, -21, 3],
    ![-4, -23, -20, 1], ![-10, -14, -22, 1], ![-6, -14, -22, 1], ![6, -15, -20, 1]]

/-- The finite witnesses at indices 80 through 95. -/
def oneOneFiveNeighborUpgradeRepresentative047WitnessPart05 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-8, -18, -22, 1], ![-8, -19, -22, 1], ![-4, -18, -22, 1], ![-4, -19, -22, 1],
    ![30, 0, 0, 15], ![-9, -16, -23, 1], ![-4, -12, -23, 1], ![-6, -23, -22, 1],
    ![8, -20, -20, 1], ![-4, -18, -23, 1], ![-2, -23, -22, 1], ![-9, -22, -23, 1],
    ![-10, -16, -24, 1], ![6, -36, -12, 3], ![-9, -24, -23, 1], ![-4, -16, -24, 1]]

/-- The finite witnesses at indices 96 through 111. -/
def oneOneFiveNeighborUpgradeRepresentative047WitnessPart06 : Fin 16 → (Fin 4 → ℤ) :=
  ![![11, -12, -21, 1], ![-2, -16, -24, 1], ![4, -16, -23, 1], ![-9, -14, -25, 1],
    ![-4, -26, -23, 1], ![-9, -18, -25, 1], ![-6, -21, -24, 3], ![-1, -26, -23, 1],
    ![-2, -12, -25, 1], ![-9, -22, -25, 1], ![4, -16, -24, 1], ![-10, -15, -26, 1],
    ![34, 0, 0, 17], ![-5, -10, -25, 5], ![-8, -19, -26, 1], ![0, -27, -18, 9]]

/-- The finite witnesses at indices 112 through 118. -/
def oneOneFiveNeighborUpgradeRepresentative047WitnessPart07 : Fin 7 → (Fin 4 → ℤ) :=
  ![![-12, -22, -26, 1], ![-8, -22, -26, 1], ![8, -15, -24, 1], ![-8, -31, -24, 1],
    ![0, -28, -21, 7], ![-9, -18, -27, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 047. -/
def oneOneFiveNeighborUpgradeRepresentative047Witnesses : Fin 119 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative047WitnessPart00
        oneOneFiveNeighborUpgradeRepresentative047WitnessPart01)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative047WitnessPart02
        oneOneFiveNeighborUpgradeRepresentative047WitnessPart03))
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative047WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative047WitnessPart05)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative047WitnessPart06
        oneOneFiveNeighborUpgradeRepresentative047WitnessPart07))

theorem oneOneFiveNeighborUpgradeRepresentative047_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (2, 3, 9) 1890
      oneOneFiveNeighborUpgradeRepresentative047Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 047. -/
def oneOneFiveNeighborUpgradeRepresentative047 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 3, 9)
  valid := by decide +kernel
  coefficient := 1890
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 21], ![0, 1, 0, 11], ![0, 0, 1, 2], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative047Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative047_checked

/-- The one one five neighbor upgrade representatives 05 data used in the quadratic-form
certificates.
-/
def oneOneFiveNeighborUpgradeRepresentatives05 :
    Fin 8 → OneOneFiveNeighborUpgradeCertificate :=
  ![oneOneFiveNeighborUpgradeRepresentative040,
    oneOneFiveNeighborUpgradeRepresentative041,
    oneOneFiveNeighborUpgradeRepresentative042,
    oneOneFiveNeighborUpgradeRepresentative043,
    oneOneFiveNeighborUpgradeRepresentative044,
    oneOneFiveNeighborUpgradeRepresentative045,
    oneOneFiveNeighborUpgradeRepresentative046,
    oneOneFiveNeighborUpgradeRepresentative047]

end Freely290
