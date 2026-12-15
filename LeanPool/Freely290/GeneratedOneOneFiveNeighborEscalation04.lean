/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationCore

/-! # Checked candidate-four extensions 32 through 39
-/


@[expose] public section

namespace Freely290

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative032WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![3, 0, 0, 1], ![3, -4, 0, 1], ![1, -4, -3, 1], ![9, 0, 0, 3], ![4, -2, -4, 1],
    ![-1, -6, -5, 1], ![3, -6, -5, 1], ![1, -6, -6, 1], ![1, -8, -6, 1], ![15, 0, 0, 5],
    ![1, -8, -7, 1], ![-1, -6, -8, 1], ![9, -12, 0, 3], ![-1, -10, -8, 1], ![-1, -7, -9, 1],
    ![0, -12, -8, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative032WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-3, -11, -9, 1], ![-3, -8, -10, 1], ![21, 0, 0, 7], ![-3, -14, -9, 1], ![-3, -7, -11, 1],
    ![3, -12, -9, 3], ![11, -4, -8, 1], ![-1, -12, -11, 1], ![1, -12, -11, 1],
    ![0, -8, -12, 1], ![-1, -15, -11, 1], ![0, -12, -12, 1], ![3, -10, -12, 1],
    ![-3, -11, -13, 1], ![27, 0, 0, 9], ![-5, -14, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative032WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -8, -14, 1], ![-1, -15, -13, 1], ![15, -20, 0, 5], ![-4, -14, -14, 1],
    ![1, -12, -14, 1], ![-3, -8, -15, 1], ![-1, -8, -15, 1], ![12, -6, -12, 3],
    ![-5, -15, -15, 1], ![-5, -16, -15, 1], ![-4, -10, -16, 1], ![1, -15, -15, 1],
    ![-4, -14, -16, 1], ![33, 0, 0, 11], ![3, -16, -15, 1], ![-7, -11, -17, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative032WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-3, -18, -15, 3], ![-1, -10, -17, 1], ![-4, -24, -14, 1], ![1, -11, -17, 1],
    ![-3, -23, -15, 1], ![-4, -10, -18, 1], ![-3, -12, -18, 1], ![-3, -14, -18, 1],
    ![-4, -16, -18, 1], ![9, -18, -15, 3], ![-4, -18, -18, 1], ![5, -20, -15, 5],
    ![-7, -15, -19, 1], ![-3, -20, -18, 1], ![4, -14, -18, 1], ![39, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative032WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-3, -22, -18, 1], ![-5, -10, -20, 1], ![3, -18, -18, 3], ![21, -28, 0, 7],
    ![-1, -12, -20, 1], ![-5, -18, -20, 1], ![-1, -16, -20, 1], ![-7, -11, -21, 1],
    ![-9, -15, -21, 1], ![-5, -15, -21, 1], ![-5, -22, -20, 1], ![3, -24, -18, 3],
    ![-1, -15, -21, 1], ![1, -11, -21, 1], ![-7, -12, -22, 1], ![-9, -22, -21, 1]]

/-- The finite witnesses at indices 80 through 88. -/
def oneOneFiveNeighborUpgradeRepresentative032WitnessPart05 : Fin 9 → (Fin 4 → ℤ) :=
  ![![-4, -14, -22, 1], ![-7, -18, -22, 1], ![16, -20, -16, 1], ![-7, -20, -22, 1],
    ![45, 0, 0, 15], ![1, -14, -22, 1], ![-9, -16, -23, 1], ![-5, -15, -23, 1],
    ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 032. -/
def oneOneFiveNeighborUpgradeRepresentative032Witnesses : Fin 89 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative032WitnessPart00
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative032WitnessPart01
        oneOneFiveNeighborUpgradeRepresentative032WitnessPart02))
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative032WitnessPart03
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative032WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative032WitnessPart05))

theorem oneOneFiveNeighborUpgradeRepresentative032_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (1, 4, 8) 1410
      oneOneFiveNeighborUpgradeRepresentative032Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 032. -/
def oneOneFiveNeighborUpgradeRepresentative032 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (1, 4, 8)
  valid := by decide +kernel
  coefficient := 1410
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 33], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative032Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative032_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative033WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![3, 0, 0, 1], ![3, -2, -2, 1], ![2, -4, -3, 1], ![9, 0, 0, 3], ![0, -3, -5, 1],
    ![4, -8, -3, 1], ![4, -8, -4, 1], ![2, -6, -6, 1], ![0, -4, -7, 1], ![15, 0, 0, 5],
    ![2, -8, -7, 1], ![8, -10, -4, 1], ![9, -6, -6, 3], ![-2, -6, -9, 1], ![8, -4, -7, 1],
    ![4, -10, -8, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative033WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-2, -6, -10, 1], ![2, -11, -9, 1], ![21, 0, 0, 7], ![-2, -12, -10, 1], ![3, -10, -10, 1],
    ![6, -12, -9, 3], ![-2, -12, -11, 1], ![-4, -8, -12, 1], ![0, -6, -12, 1],
    ![-4, -12, -12, 1], ![-4, -16, -11, 1], ![0, -16, -11, 1], ![-4, -11, -13, 1],
    ![0, -10, -13, 1], ![27, 0, 0, 9], ![-5, -8, -14, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative033WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![7, -10, -12, 1], ![4, -11, -13, 1], ![15, -10, -10, 5], ![2, -10, -14, 1],
    ![-5, -16, -14, 1], ![-4, -12, -15, 1], ![0, -19, -13, 1], ![0, -9, -15, 3],
    ![-6, -16, -15, 1], ![-4, -10, -16, 1], ![2, -18, -14, 1], ![-4, -14, -16, 1],
    ![0, -12, -16, 1], ![33, 0, 0, 11], ![-6, -11, -17, 1], ![-4, -18, -16, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative033WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![12, -24, -9, 3], ![-2, -14, -17, 1], ![3, -16, -16, 1], ![2, -11, -17, 1],
    ![-5, -12, -18, 1], ![-5, -14, -18, 1], ![-2, -19, -17, 1], ![4, -14, -17, 1],
    ![-2, -16, -18, 1], ![12, -24, -12, 3], ![-4, -11, -19, 1], ![10, -20, -15, 5],
    ![0, -22, -17, 1], ![-2, -15, -19, 1], ![-5, -22, -18, 1], ![39, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative033WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-8, -14, -20, 1], ![2, -15, -19, 1], ![6, -18, -18, 3], ![21, -14, -14, 7],
    ![0, -28, -16, 1], ![19, -10, -14, 1], ![-6, -11, -21, 1], ![-4, -11, -21, 1],
    ![-8, -22, -20, 1], ![-8, -18, -21, 1], ![-8, -19, -21, 1], ![0, -12, -21, 3],
    ![-2, -18, -21, 1], ![-6, -12, -22, 1], ![-5, -14, -22, 1], ![-5, -16, -22, 1]]

/-- The finite witnesses at indices 80 through 93. -/
def oneOneFiveNeighborUpgradeRepresentative033WitnessPart05 : Fin 14 → (Fin 4 → ℤ) :=
  ![![-6, -18, -22, 1], ![8, -14, -20, 1], ![-6, -20, -22, 1], ![11, -22, -18, 1],
    ![45, 0, 0, 15], ![-6, -15, -23, 1], ![2, -16, -22, 1], ![-8, -19, -23, 1],
    ![-8, -20, -23, 1], ![-4, -19, -23, 1], ![-4, -20, -23, 1], ![-9, -14, -24, 1],
    ![-8, -16, -24, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 033. -/
def oneOneFiveNeighborUpgradeRepresentative033Witnesses : Fin 94 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative033WitnessPart00
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative033WitnessPart01
        oneOneFiveNeighborUpgradeRepresentative033WitnessPart02))
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative033WitnessPart03
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative033WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative033WitnessPart05))

theorem oneOneFiveNeighborUpgradeRepresentative033_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (1, 4, 9) 1490
      oneOneFiveNeighborUpgradeRepresentative033Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 033. -/
def oneOneFiveNeighborUpgradeRepresentative033 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (1, 4, 9)
  valid := by decide +kernel
  coefficient := 1490
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 31], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative033Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative033_checked

/-- The checked finite certificate for representative 034. -/
def oneOneFiveNeighborUpgradeRepresentative034 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 2, 4)
  valid := by decide +kernel
  coefficient := 10
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 8], ![0, 1, 0, 8], ![0, 0, 1, 6], ![0, 0, 0, 5]]
  tail_checked := by decide +kernel
  witnesses := ![![2, 0, 0, 1]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 035. -/
def oneOneFiveNeighborUpgradeRepresentative035 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 2, 5)
  valid := by decide +kernel
  coefficient := 6
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 3], ![0, 1, 0, 3], ![0, 0, 1, 2], ![0, 0, 0, 2]]
  tail_checked := by decide +kernel
  witnesses := ![![2, 0, 0, 1], ![4, -2, 0, 1]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 036. -/
def oneOneFiveNeighborUpgradeRepresentative036 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 2, 6)
  valid := by decide +kernel
  coefficient := 60
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 7], ![0, 1, 0, 7], ![0, 0, 1, 4], ![0, 0, 0, 5]]
  tail_checked := by decide +kernel
  witnesses := ![![2, 0, 0, 1], ![0, 0, -2, 1], ![0, -4, -2, 1], ![6, 0, 0, 3]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative037WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, 0, 0, 1], ![1, -1, -2, 1], ![0, -2, -3, 1], ![6, 0, 0, 3], ![1, -7, -2, 1],
    ![0, -3, -5, 1], ![-1, -6, -5, 1], ![1, -7, -5, 1], ![6, -8, -3, 1], ![10, 0, 0, 5],
    ![0, -6, -7, 1], ![7, -10, -3, 1], ![3, -3, -6, 3], ![-2, -8, -8, 1], ![3, -14, -3, 1],
    ![-3, -7, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative037WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, -10, -8, 1], ![-2, -10, -9, 1], ![14, 0, 0, 7], ![-3, -9, -10, 1], ![-2, -13, -9, 1],
    ![0, -6, -9, 3], ![-2, -8, -11, 1], ![-1, -13, -10, 1], ![0, -10, -11, 1],
    ![-3, -15, -10, 1], ![-1, -17, -9, 1], ![2, -12, -11, 1], ![2, -13, -11, 1],
    ![-4, -7, -13, 1], ![18, 0, 0, 9], ![-3, -11, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative037WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-1, -19, -10, 1], ![-2, -13, -13, 1], ![5, -5, -10, 5], ![10, -21, -3, 1],
    ![-3, -16, -13, 1], ![-5, -17, -13, 1], ![-6, -8, -15, 1], ![3, -21, -6, 3],
    ![4, -15, -13, 1], ![-2, -12, -15, 1], ![-4, -20, -13, 1], ![-6, -8, -16, 1],
    ![-4, -10, -16, 1], ![22, 0, 0, 11], ![-6, -14, -16, 1], ![1, -16, -15, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative037WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -9, -15, 3], ![-7, -11, -17, 1], ![-3, -20, -15, 1], ![-6, -14, -17, 1],
    ![-2, -13, -17, 1], ![-3, -15, -17, 1], ![-7, -9, -18, 1], ![-5, -11, -18, 1],
    ![-5, -13, -18, 1], ![-3, -18, -15, 3], ![-7, -20, -17, 1], ![0, -10, -15, 5],
    ![-8, -10, -19, 1], ![-6, -12, -19, 1], ![-5, -19, -18, 1], ![26, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 77. -/
def oneOneFiveNeighborUpgradeRepresentative037WitnessPart04 : Fin 14 → (Fin 4 → ℤ) :=
  ![![1, -17, -18, 1], ![-5, -21, -18, 1], ![3, -21, -15, 3], ![7, -7, -14, 7],
    ![-4, -19, -19, 1], ![-1, -18, -19, 1], ![-6, -21, -19, 1], ![-1, -23, -18, 1],
    ![-5, -22, -19, 1], ![-8, -11, -21, 1], ![-9, -14, -21, 1], ![18, -24, -9, 3],
    ![-6, -30, -16, 1], ![-6, -17, -21, 1]]

/-- The complete checked witness vector for representative 037. -/
def oneOneFiveNeighborUpgradeRepresentative037Witnesses : Fin 78 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative037WitnessPart00
      oneOneFiveNeighborUpgradeRepresentative037WitnessPart01)
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative037WitnessPart02
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative037WitnessPart03
        oneOneFiveNeighborUpgradeRepresentative037WitnessPart04))

theorem oneOneFiveNeighborUpgradeRepresentative037_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (2, 2, 7) 310
      oneOneFiveNeighborUpgradeRepresentative037Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 037. -/
def oneOneFiveNeighborUpgradeRepresentative037 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 2, 7)
  valid := by decide +kernel
  coefficient := 310
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 13], ![0, 1, 0, 13], ![0, 0, 1, 6], ![0, 0, 0, 10]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative037Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative037_checked

/-- The checked finite certificate for representative 038. -/
def oneOneFiveNeighborUpgradeRepresentative038 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 2, 8)
  valid := by decide +kernel
  coefficient := 90
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 6], ![0, 1, 0, 6], ![0, 0, 1, 2], ![0, 0, 0, 5]]
  tail_checked := by decide +kernel
  witnesses :=
    ![![2, 0, 0, 1], ![0, -2, -2, 1], ![2, -4, -2, 1], ![6, 0, 0, 3], ![2, -4, -4, 1],
      ![2, -6, -4, 1]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative039WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, 0, 0, 1], ![2, -3, -1, 1], ![1, -3, -3, 1], ![6, 0, 0, 3], ![4, -5, -3, 1],
    ![0, -5, -5, 1], ![-1, -3, -6, 1], ![1, -5, -6, 1], ![-2, -3, -7, 1], ![10, 0, 0, 5],
    ![-1, -8, -7, 1], ![-2, -6, -8, 1], ![6, -9, -3, 3], ![1, -14, -3, 1], ![-2, -7, -9, 1],
    ![-3, -9, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative039WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -12, -8, 1], ![-1, -11, -9, 1], ![14, 0, 0, 7], ![2, -15, -7, 1], ![-3, -7, -11, 1],
    ![3, -9, -9, 3], ![0, -9, -11, 1], ![-4, -12, -11, 1], ![-4, -13, -11, 1],
    ![0, -18, -8, 1], ![2, -18, -8, 1], ![1, -14, -11, 1], ![-4, -9, -13, 1],
    ![-5, -11, -13, 1], ![18, 0, 0, 9], ![-3, -13, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative039WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-5, -9, -14, 1], ![-5, -11, -14, 1], ![10, -15, -5, 5], ![-3, -13, -14, 1],
    ![-6, -7, -15, 1], ![-3, -15, -14, 1], ![-5, -12, -15, 1], ![12, -15, -9, 3],
    ![3, -21, -11, 1], ![-6, -8, -16, 1], ![-4, -10, -16, 1], ![-4, -12, -16, 1],
    ![-6, -14, -16, 1], ![22, 0, 0, 11], ![-6, -16, -16, 1], ![-6, -11, -17, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative039WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -15, -15, 3], ![-4, -18, -16, 1], ![-5, -15, -17, 1], ![-5, -16, -17, 1],
    ![-4, -20, -16, 1], ![-7, -18, -17, 1], ![5, -19, -15, 1], ![-6, -22, -16, 1],
    ![-6, -20, -17, 1], ![-3, -9, -18, 3], ![-7, -11, -19, 1], ![5, -15, -15, 5],
    ![-4, -13, -19, 1], ![-8, -16, -19, 1], ![-8, -17, -19, 1], ![26, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative039WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -26, -16, 1], ![-3, -18, -19, 1], ![3, -15, -18, 3], ![14, -21, -7, 7],
    ![-5, -21, -19, 1], ![-7, -22, -19, 1], ![1, -19, -19, 1], ![-8, -13, -21, 1],
    ![-9, -15, -21, 1], ![8, -24, -16, 1], ![-7, -17, -21, 1], ![-6, -9, -21, 3],
    ![-1, -24, -19, 1], ![-9, -11, -22, 1], ![-7, -13, -22, 1], ![-7, -15, -22, 1]]

/-- The finite witnesses at indices 80 through 95. -/
def oneOneFiveNeighborUpgradeRepresentative039WitnessPart05 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-9, -17, -22, 1], ![-3, -21, -21, 1], ![-9, -19, -22, 1], ![-3, -17, -22, 1],
    ![30, 0, 0, 15], ![-7, -21, -22, 1], ![-9, -16, -23, 1], ![-8, -17, -23, 1],
    ![-7, -23, -22, 1], ![-5, -23, -22, 1], ![-8, -20, -23, 1], ![-9, -21, -23, 1],
    ![-10, -14, -24, 1], ![-3, -24, -21, 3], ![-3, -25, -22, 1], ![-8, -18, -24, 1]]

/-- The finite witnesses at indices 96 through 97. -/
def oneOneFiveNeighborUpgradeRepresentative039WitnessPart06 : Fin 2 → (Fin 4 → ℤ) :=
  ![![-6, -18, -24, 1], ![-8, -20, -24, 1]]

/-- The complete checked witness vector for representative 039. -/
def oneOneFiveNeighborUpgradeRepresentative039Witnesses : Fin 98 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative039WitnessPart00
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative039WitnessPart01
        oneOneFiveNeighborUpgradeRepresentative039WitnessPart02))
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative039WitnessPart03
        oneOneFiveNeighborUpgradeRepresentative039WitnessPart04)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative039WitnessPart05
        oneOneFiveNeighborUpgradeRepresentative039WitnessPart06))

theorem oneOneFiveNeighborUpgradeRepresentative039_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (2, 2, 9) 390
      oneOneFiveNeighborUpgradeRepresentative039Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 039. -/
def oneOneFiveNeighborUpgradeRepresentative039 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (2, 2, 9)
  valid := by decide +kernel
  coefficient := 390
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 11], ![0, 1, 0, 11], ![0, 0, 1, 2], ![0, 0, 0, 10]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative039Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative039_checked

/-- The one one five neighbor upgrade representatives 04 data used in the quadratic-form
certificates.
-/
def oneOneFiveNeighborUpgradeRepresentatives04 :
    Fin 8 → OneOneFiveNeighborUpgradeCertificate :=
  ![oneOneFiveNeighborUpgradeRepresentative032,
    oneOneFiveNeighborUpgradeRepresentative033,
    oneOneFiveNeighborUpgradeRepresentative034,
    oneOneFiveNeighborUpgradeRepresentative035,
    oneOneFiveNeighborUpgradeRepresentative036,
    oneOneFiveNeighborUpgradeRepresentative037,
    oneOneFiveNeighborUpgradeRepresentative038,
    oneOneFiveNeighborUpgradeRepresentative039]

end Freely290
