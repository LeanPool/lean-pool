/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationCore

/-! # Checked candidate-four extensions 64 through 71
-/


@[expose] public section

namespace Freely290

/-- The checked finite certificate for representative 064. -/
def oneOneFiveNeighborUpgradeRepresentative064 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (3, 4, 1)
  valid := by decide +kernel
  coefficient := 2
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 5], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 4]]
  tail_checked := by decide +kernel
  witnesses := ![![0, 0, 0, 0]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative065WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, 0, 0, 1], ![1, -3, -1, 1], ![0, -4, -2, 1], ![3, 0, 0, 3], ![3, -4, -3, 1],
    ![5, -3, -3, 1], ![-1, -3, -5, 1], ![4, -6, -4, 1], ![7, -8, -2, 1], ![5, 0, 0, 5],
    ![0, -8, -6, 1], ![1, -11, -5, 1], ![3, -9, -3, 3], ![3, -10, -6, 1], ![0, -4, -8, 1],
    ![0, -8, -8, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative065WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, -12, -7, 1], ![-1, -6, -9, 1], ![7, 0, 0, 7], ![-3, -11, -9, 1], ![5, -10, -8, 1],
    ![0, -12, -6, 3], ![-1, -10, -10, 1], ![0, -16, -8, 1], ![-3, -8, -11, 1],
    ![3, -14, -9, 1], ![-5, -12, -11, 1], ![-1, -12, -11, 1], ![-3, -8, -12, 1],
    ![-5, -15, -11, 1], ![9, 0, 0, 9], ![1, -10, -12, 1]]

/-- The finite witnesses at indices 32 through 38. -/
def oneOneFiveNeighborUpgradeRepresentative065WitnessPart02 : Fin 7 → (Fin 4 → ℤ) :=
  ![![9, -16, -8, 1], ![-5, -11, -13, 1], ![5, -15, -5, 5], ![-3, -19, -11, 1],
    ![1, -11, -13, 1], ![-5, -10, -14, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 065. -/
def oneOneFiveNeighborUpgradeRepresentative065Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  Fin.append
    oneOneFiveNeighborUpgradeRepresentative065WitnessPart00
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative065WitnessPart01
      oneOneFiveNeighborUpgradeRepresentative065WitnessPart02)

theorem oneOneFiveNeighborUpgradeRepresentative065_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (3, 4, 2) 610
      oneOneFiveNeighborUpgradeRepresentative065Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 065. -/
def oneOneFiveNeighborUpgradeRepresentative065 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (3, 4, 2)
  valid := by decide +kernel
  coefficient := 610
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 23], ![0, 1, 0, 13], ![0, 0, 1, 26], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative065Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative065_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative066WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, 0, 0, 1], ![1, -4, 0, 1], ![1, -4, -2, 1], ![3, 0, 0, 3], ![0, -2, -4, 1],
    ![0, -6, -4, 1], ![-2, -5, -5, 1], ![2, -5, -5, 1], ![4, -4, -5, 1], ![5, 0, 0, 5],
    ![1, -8, -6, 1], ![0, -6, -7, 1], ![3, -12, 0, 3], ![-3, -6, -8, 1], ![1, -4, -8, 1],
    ![-3, -10, -8, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative066WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-2, -5, -9, 1], ![-4, -9, -9, 1], ![7, 0, 0, 7], ![-3, -14, -8, 1], ![-2, -8, -10, 1],
    ![3, -12, -6, 3], ![6, -5, -9, 1], ![1, -16, -8, 1], ![-4, -10, -11, 1],
    ![0, -9, -11, 1], ![1, -14, -10, 1], ![-4, -8, -12, 1], ![-3, -10, -12, 1],
    ![-4, -12, -12, 1], ![9, 0, 0, 9], ![-6, -8, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative066WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-2, -8, -13, 1], ![-4, -12, -13, 1], ![5, -20, 0, 5], ![0, -12, -13, 1],
    ![-6, -10, -14, 1], ![-6, -12, -14, 1], ![-4, -17, -13, 1], ![0, -6, -12, 3],
    ![2, -8, -14, 1], ![-4, -9, -15, 1], ![-2, -9, -15, 1], ![-6, -14, -15, 1],
    ![1, -16, -14, 1], ![11, 0, 0, 11], ![-6, -17, -15, 1], ![-3, -10, -16, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative066WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -18, -12, 3], ![-3, -14, -16, 1], ![0, -12, -16, 1], ![-8, -9, -17, 1],
    ![-6, -12, -17, 1], ![-3, -18, -16, 1], ![-2, -12, -17, 1], ![0, -9, -17, 1],
    ![4, -14, -16, 1], ![-6, -15, -15, 3], ![2, -12, -17, 1], ![5, -20, -10, 5],
    ![-7, -16, -18, 1], ![-2, -14, -18, 1], ![-7, -18, -18, 1], ![13, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 68. -/
def oneOneFiveNeighborUpgradeRepresentative066WitnessPart04 : Fin 5 → (Fin 4 → ℤ) :=
  ![![1, -14, -18, 1], ![0, -24, -16, 1], ![6, -15, -15, 3], ![7, -28, 0, 7], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 066. -/
def oneOneFiveNeighborUpgradeRepresentative066Witnesses : Fin 69 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative066WitnessPart00
      oneOneFiveNeighborUpgradeRepresentative066WitnessPart01)
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative066WitnessPart02
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative066WitnessPart03
        oneOneFiveNeighborUpgradeRepresentative066WitnessPart04))

theorem oneOneFiveNeighborUpgradeRepresentative066_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (3, 4, 3) 1090
      oneOneFiveNeighborUpgradeRepresentative066Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 066. -/
def oneOneFiveNeighborUpgradeRepresentative066 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (3, 4, 3)
  valid := by decide +kernel
  coefficient := 1090
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 21], ![0, 1, 0, 11], ![0, 0, 1, 22], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative066Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative066_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative067WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, 0, 0, 1], ![3, -1, -1, 1], ![3, -2, -2, 1], ![3, 0, 0, 3], ![0, -4, -4, 1],
    ![1, -6, -4, 1], ![1, -4, -5, 1], ![3, -4, -5, 1], ![-1, -6, -6, 1], ![5, 0, 0, 5],
    ![-3, -6, -7, 1], ![1, -6, -7, 1], ![9, -3, -3, 3], ![0, -4, -8, 1], ![0, -8, -8, 1],
    ![-1, -14, -6, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative067WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-3, -8, -9, 1], ![-1, -9, -9, 1], ![7, 0, 0, 7], ![-4, -8, -10, 1], ![-4, -10, -10, 1],
    ![9, -6, -6, 3], ![-5, -6, -11, 1], ![-3, -9, -11, 1], ![-1, -16, -9, 1],
    ![1, -9, -11, 1], ![-4, -6, -12, 1], ![-4, -10, -12, 1], ![0, -8, -12, 1],
    ![5, -9, -11, 1], ![9, 0, 0, 9], ![-3, -9, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative067WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-5, -12, -13, 1], ![5, -8, -12, 1], ![15, -5, -5, 5], ![-4, -8, -14, 1],
    ![3, -20, -10, 1], ![-1, -10, -14, 1], ![-4, -14, -14, 1], ![0, -12, -12, 3],
    ![-5, -10, -15, 1], ![7, -9, -13, 1], ![-7, -14, -15, 1], ![-3, -14, -15, 1],
    ![-1, -18, -14, 1], ![11, 0, 0, 11], ![-3, -10, -16, 1], ![-1, -20, -14, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative067WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![3, -18, -12, 3], ![0, -12, -16, 1], ![-7, -9, -17, 1], ![-5, -21, -15, 1],
    ![-3, -18, -16, 1], ![-1, -9, -17, 1], ![-5, -16, -17, 1], ![-5, -17, -17, 1],
    ![-3, -17, -17, 1], ![3, -12, -15, 3], ![-5, -14, -18, 1], ![15, -10, -10, 5],
    ![-4, -16, -18, 1], ![3, -16, -17, 1], ![-7, -10, -19, 1], ![13, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative067WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-5, -14, -19, 1], ![-7, -24, -17, 1], ![9, -12, -15, 3], ![21, -7, -7, 7],
    ![1, -10, -19, 1], ![3, -18, -18, 1], ![-4, -10, -20, 1], ![-4, -14, -20, 1],
    ![3, -14, -19, 1], ![-3, -16, -20, 1], ![-4, -18, -20, 1], ![-3, -18, -18, 3],
    ![0, -16, -20, 1], ![-3, -20, -20, 1], ![-7, -17, -21, 1], ![-5, -17, -21, 1]]

/-- The finite witnesses at indices 80 through 93. -/
def oneOneFiveNeighborUpgradeRepresentative067WitnessPart05 : Fin 14 → (Fin 4 → ℤ) :=
  ![![-1, -12, -21, 1], ![-7, -20, -21, 1], ![-9, -12, -22, 1], ![-3, -24, -20, 1],
    ![15, 0, 0, 15], ![-9, -18, -22, 1], ![-4, -16, -22, 1], ![-9, -20, -22, 1],
    ![-1, -14, -22, 1], ![-1, -16, -22, 1], ![-4, -32, -18, 1], ![-11, -17, -23, 1],
    ![-9, -18, -23, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 067. -/
def oneOneFiveNeighborUpgradeRepresentative067Witnesses : Fin 94 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative067WitnessPart00
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative067WitnessPart01
        oneOneFiveNeighborUpgradeRepresentative067WitnessPart02))
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative067WitnessPart03
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative067WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative067WitnessPart05))

theorem oneOneFiveNeighborUpgradeRepresentative067_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (3, 4, 4) 1490
      oneOneFiveNeighborUpgradeRepresentative067Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 067. -/
def oneOneFiveNeighborUpgradeRepresentative067 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (3, 4, 4)
  valid := by decide +kernel
  coefficient := 1490
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 19], ![0, 1, 0, 9], ![0, 0, 1, 18], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative067Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative067_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative068WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, 0, 0, 1], ![2, -3, -1, 1], ![2, -4, -2, 1], ![3, 0, 0, 3], ![1, -4, -4, 1],
    ![-2, -3, -5, 1], ![0, -6, -5, 1], ![-2, -4, -6, 1], ![4, -6, -5, 1], ![5, 0, 0, 5],
    ![-2, -7, -7, 1], ![0, -8, -7, 1], ![6, -9, -3, 3], ![1, -4, -8, 1], ![-3, -10, -8, 1],
    ![-4, -7, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative068WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -7, -9, 1], ![2, -6, -9, 1], ![7, 0, 0, 7], ![4, -7, -9, 1], ![8, -4, -8, 1],
    ![6, -12, -6, 3], ![-2, -7, -11, 1], ![0, -7, -11, 1], ![-4, -12, -11, 1],
    ![5, -10, -10, 1], ![-4, -18, -9, 1], ![0, -6, -12, 1], ![0, -10, -12, 1],
    ![4, -12, -11, 1], ![9, 0, 0, 9], ![-2, -10, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative068WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![5, -6, -12, 1], ![-4, -14, -13, 1], ![10, -15, -5, 5], ![-3, -10, -14, 1],
    ![-3, -12, -14, 1], ![4, -16, -12, 1], ![-2, -14, -14, 1], ![3, -12, -12, 3],
    ![-2, -8, -15, 1], ![5, -18, -12, 1], ![-6, -15, -15, 1], ![-6, -16, -15, 1],
    ![6, -10, -14, 1], ![11, 0, 0, 11], ![0, -16, -15, 1], ![-3, -14, -16, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative068WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-6, -9, -15, 3], ![-8, -10, -17, 1], ![-4, -10, -17, 1], ![-6, -14, -17, 1],
    ![1, -16, -16, 1], ![-2, -14, -17, 1], ![4, -14, -16, 1], ![-6, -10, -18, 1],
    ![-6, -19, -17, 1], ![0, -18, -15, 3], ![-6, -16, -18, 1], ![10, -20, -10, 5],
    ![-6, -18, -18, 1], ![-8, -12, -19, 1], ![2, -12, -18, 1], ![13, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative068WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -15, -19, 1], ![8, -10, -17, 1], ![-6, -12, -18, 3], ![14, -21, -7, 7],
    ![-8, -14, -20, 1], ![-4, -12, -20, 1], ![2, -15, -19, 1], ![-8, -18, -20, 1],
    ![-8, -23, -19, 1], ![4, -15, -19, 1], ![1, -12, -20, 1], ![12, -18, -15, 3],
    ![-8, -22, -20, 1], ![-10, -18, -21, 1], ![-10, -19, -21, 1], ![-6, -19, -21, 1]]

/-- The finite witnesses at indices 80 through 95. -/
def oneOneFiveNeighborUpgradeRepresentative068WitnessPart05 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, -20, -20, 1], ![-10, -14, -22, 1], ![-10, -16, -22, 1], ![-8, -26, -20, 1],
    ![15, 0, 0, 15], ![-2, -12, -22, 1], ![2, -18, -21, 1], ![-3, -18, -22, 1],
    ![-10, -22, -22, 1], ![-10, -16, -23, 1], ![-6, -15, -23, 1], ![-10, -24, -22, 1],
    ![-4, -16, -23, 1], ![-6, -21, -21, 3], ![-2, -16, -23, 1], ![8, -15, -21, 1]]

/-- The finite witnesses at indices 96 through 111. -/
def oneOneFiveNeighborUpgradeRepresentative068WitnessPart06 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-8, -12, -24, 1], ![-8, -16, -24, 1], ![-8, -24, -23, 1], ![-4, -14, -24, 1],
    ![-8, -20, -24, 1], ![-4, -18, -24, 1], ![0, -24, -21, 3], ![4, -16, -23, 1],
    ![1, -32, -20, 1], ![-12, -18, -25, 1], ![-10, -19, -25, 1], ![6, -16, -23, 1],
    ![17, 0, 0, 17], ![5, -20, -20, 5], ![-12, -23, -25, 1], ![18, -27, -9, 9]]

/-- The finite witnesses at indices 112 through 113. -/
def oneOneFiveNeighborUpgradeRepresentative068WitnessPart07 : Fin 2 → (Fin 4 → ℤ) :=
  ![![-11, -16, -26, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 068. -/
def oneOneFiveNeighborUpgradeRepresentative068Witnesses : Fin 114 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative068WitnessPart00
        oneOneFiveNeighborUpgradeRepresentative068WitnessPart01)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative068WitnessPart02
        oneOneFiveNeighborUpgradeRepresentative068WitnessPart03))
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative068WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative068WitnessPart05)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative068WitnessPart06
        oneOneFiveNeighborUpgradeRepresentative068WitnessPart07))

theorem oneOneFiveNeighborUpgradeRepresentative068_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (3, 4, 5) 1810
      oneOneFiveNeighborUpgradeRepresentative068Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 068. -/
def oneOneFiveNeighborUpgradeRepresentative068 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (3, 4, 5)
  valid := by decide +kernel
  coefficient := 1810
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 17], ![0, 1, 0, 7], ![0, 0, 1, 14], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative068Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative068_checked

/-- The checked finite certificate for representative 069. -/
def oneOneFiveNeighborUpgradeRepresentative069 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (3, 4, 6)
  valid := by decide +kernel
  coefficient := 82
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 3], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 4]]
  tail_checked := by decide +kernel
  witnesses :=
    ![![1, 0, 0, 1], ![0, -2, -2, 1], ![-1, -3, -3, 1], ![3, 0, 0, 3], ![1, -7, -3, 1],
      ![0, 0, 0, 0]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, 0, 0, 1], ![1, -2, -2, 1], ![4, -4, -1, 1], ![3, 0, 0, 3], ![0, -6, -4, 1],
    ![0, -5, -5, 1], ![6, -6, -3, 1], ![1, -4, -6, 1], ![2, -6, -6, 1], ![5, 0, 0, 5],
    ![2, -5, -7, 1], ![-3, -6, -8, 1], ![3, -6, -6, 3], ![-3, -10, -8, 1],
    ![-2, -13, -7, 1], ![-2, -9, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, -12, -8, 1], ![-2, -6, -10, 1], ![7, 0, 0, 7], ![1, -8, -10, 1], ![-4, -6, -11, 1],
    ![12, -12, -3, 3], ![-2, -14, -10, 1], ![2, -6, -11, 1], ![-4, -8, -12, 1],
    ![-3, -10, -12, 1], ![-4, -12, -12, 1], ![8, -13, -9, 1], ![-6, -9, -13, 1],
    ![-2, -9, -13, 1], ![9, 0, 0, 9], ![6, -13, -11, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-6, -8, -14, 1], ![-3, -18, -12, 1], ![5, -10, -10, 5], ![-6, -14, -14, 1],
    ![1, -10, -14, 1], ![-6, -10, -15, 1], ![2, -12, -14, 1], ![0, -18, -12, 3],
    ![-2, -13, -15, 1], ![-4, -21, -13, 1], ![2, -10, -15, 1], ![-3, -10, -16, 1],
    ![-4, -18, -15, 1], ![11, 0, 0, 11], ![0, -12, -16, 1], ![-6, -9, -17, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -15, -15, 3], ![-4, -13, -17, 1], ![1, -16, -16, 1], ![0, -21, -15, 1],
    ![0, -13, -17, 1], ![-7, -12, -18, 1], ![-7, -14, -18, 1], ![-2, -10, -18, 1],
    ![-4, -20, -17, 1], ![18, -18, -9, 3], ![-2, -16, -18, 1], ![20, -20, -5, 5],
    ![-6, -14, -19, 1], ![-4, -14, -19, 1], ![-2, -13, -19, 1], ![13, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, -13, -19, 1], ![-7, -12, -20, 1], ![3, -12, -18, 3], ![7, -14, -14, 7],
    ![-3, -14, -20, 1], ![-2, -24, -18, 1], ![0, -10, -20, 1], ![-10, -12, -21, 1],
    ![-6, -12, -21, 1], ![-8, -16, -21, 1], ![0, -18, -20, 1], ![6, -18, -18, 3],
    ![-3, -22, -20, 1], ![-7, -24, -20, 1], ![-8, -21, -21, 1], ![-7, -14, -22, 1]]

/-- The finite witnesses at indices 80 through 95. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart05 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-7, -16, -22, 1], ![0, -32, -16, 1], ![-6, -18, -22, 1], ![-3, -26, -20, 1],
    ![15, 0, 0, 15], ![-10, -13, -23, 1], ![-7, -22, -22, 1], ![6, -12, -21, 1],
    ![-8, -18, -23, 1], ![-6, -18, -23, 1], ![-2, -13, -23, 1], ![-8, -21, -23, 1],
    ![-6, -21, -23, 1], ![6, -15, -21, 3], ![-8, -16, -24, 1], ![0, -18, -23, 1]]

/-- The finite witnesses at indices 96 through 111. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart06 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -14, -24, 1], ![-8, -20, -24, 1], ![-4, -18, -24, 1], ![-3, -18, -24, 1],
    ![-12, -13, -25, 1], ![-10, -16, -25, 1], ![-9, -18, -24, 3], ![-6, -16, -25, 1],
    ![-4, -13, -25, 1], ![13, -22, -20, 1], ![1, -20, -24, 1], ![-2, -16, -25, 1],
    ![17, 0, 0, 17], ![0, -30, -20, 5], ![-10, -18, -26, 1], ![9, -18, -18, 9]]

/-- The finite witnesses at indices 112 through 127. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart07 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-6, -25, -25, 1], ![-7, -20, -26, 1], ![16, -22, -20, 1], ![-7, -22, -26, 1],
    ![28, -28, -7, 7], ![-10, -14, -27, 1], ![-8, -14, -27, 1], ![-10, -26, -26, 1],
    ![-9, -30, -24, 3], ![-12, -22, -27, 1], ![2, -25, -25, 1], ![-6, -21, -27, 1],
    ![-6, -22, -27, 1], ![-4, -21, -27, 1], ![-4, -22, -27, 1], ![-8, -14, -28, 1]]

/-- The finite witnesses at indices 128 through 138. -/
def oneOneFiveNeighborUpgradeRepresentative070WitnessPart08 : Fin 11 → (Fin 4 → ℤ) :=
  ![![-8, -18, -28, 1], ![-6, -39, -21, 3], ![-7, -20, -28, 1], ![-8, -22, -28, 1],
    ![-3, -14, -28, 1], ![-4, -20, -28, 1], ![0, -25, -25, 5], ![19, 0, 0, 19],
    ![-14, -20, -29, 1], ![-12, -21, -29, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 070. -/
def oneOneFiveNeighborUpgradeRepresentative070Witnesses : Fin 139 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative070WitnessPart00
        oneOneFiveNeighborUpgradeRepresentative070WitnessPart01)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative070WitnessPart02
        oneOneFiveNeighborUpgradeRepresentative070WitnessPart03))
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative070WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative070WitnessPart05)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative070WitnessPart06
        (Fin.append
          oneOneFiveNeighborUpgradeRepresentative070WitnessPart07
          oneOneFiveNeighborUpgradeRepresentative070WitnessPart08)))

theorem oneOneFiveNeighborUpgradeRepresentative070_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (3, 4, 7) 2210
      oneOneFiveNeighborUpgradeRepresentative070Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 070. -/
def oneOneFiveNeighborUpgradeRepresentative070 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (3, 4, 7)
  valid := by decide +kernel
  coefficient := 2210
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 13], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative070Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative070_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, 0, 0, 1], ![1, -4, -1, 1], ![3, -4, -2, 1], ![3, 0, 0, 3], ![1, -6, -4, 1],
    ![1, -5, -5, 1], ![-1, -4, -6, 1], ![1, -10, -4, 1], ![-3, -5, -7, 1], ![5, 0, 0, 5],
    ![-1, -9, -7, 1], ![0, -4, -8, 1], ![3, -12, -3, 3], ![-3, -5, -9, 1], ![4, -6, -8, 1],
    ![0, -12, -8, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -6, -10, 1], ![-1, -12, -9, 1], ![7, 0, 0, 7], ![-4, -12, -10, 1], ![-5, -9, -11, 1],
    ![9, -12, -6, 3], ![4, -10, -10, 1], ![-4, -6, -12, 1], ![-4, -10, -12, 1],
    ![0, -8, -12, 1], ![1, -14, -11, 1], ![-5, -8, -13, 1], ![4, -16, -10, 1],
    ![-5, -18, -11, 1], ![9, 0, 0, 9], ![-1, -13, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -10, -14, 1], ![-4, -12, -14, 1], ![5, -20, -5, 5], ![9, -13, -11, 1],
    ![-7, -10, -15, 1], ![-3, -10, -15, 1], ![-1, -9, -15, 1], ![3, -18, -12, 3],
    ![1, -10, -15, 1], ![4, -14, -14, 1], ![-3, -10, -16, 1], ![4, -16, -14, 1],
    ![-3, -14, -16, 1], ![11, 0, 0, 11], ![1, -12, -16, 1], ![-7, -13, -17, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![3, -15, -15, 3], ![1, -16, -16, 1], ![-1, -13, -17, 1], ![4, -14, -16, 1],
    ![-5, -10, -18, 1], ![-4, -12, -18, 1], ![-4, -14, -18, 1], ![-5, -16, -18, 1],
    ![-5, -21, -17, 1], ![-3, -12, -18, 3], ![-7, -13, -19, 1], ![15, -20, -10, 5],
    ![-3, -13, -19, 1], ![-1, -10, -19, 1], ![-3, -26, -16, 1], ![13, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![1, -13, -19, 1], ![-4, -10, -20, 1], ![3, -30, -12, 3], ![7, -28, -7, 7],
    ![-3, -16, -20, 1], ![-4, -18, -20, 1], ![-9, -13, -21, 1], ![0, -16, -20, 1],
    ![-7, -16, -21, 1], ![-5, -16, -21, 1], ![-4, -22, -20, 1], ![-9, -15, -21, 3],
    ![-1, -25, -19, 1], ![-9, -14, -22, 1], ![-9, -16, -22, 1], ![-4, -12, -22, 1]]

/-- The finite witnesses at indices 80 through 95. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart05 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -30, -18, 1], ![-9, -24, -21, 1], ![-4, -18, -22, 1], ![-3, -29, -19, 1],
    ![15, 0, 0, 15], ![-1, -18, -22, 1], ![-11, -18, -23, 1], ![-7, -18, -23, 1],
    ![7, -13, -21, 1], ![-11, -21, -23, 1], ![-7, -21, -23, 1], ![-11, -14, -24, 1],
    ![-7, -12, -24, 1], ![-3, -27, -21, 3], ![-3, -29, -21, 1], ![-9, -25, -23, 1]]

/-- The finite witnesses at indices 96 through 111. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart06 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-7, -20, -24, 1], ![-11, -22, -24, 1], ![1, -21, -23, 1], ![-9, -13, -25, 1],
    ![-7, -13, -25, 1], ![-7, -24, -24, 1], ![0, -12, -24, 3], ![-11, -21, -25, 1],
    ![7, -14, -23, 1], ![-5, -20, -25, 1], ![-5, -21, -25, 1], ![-12, -16, -26, 1],
    ![17, 0, 0, 17], ![5, -30, -20, 5], ![-5, -14, -26, 1], ![9, -36, -9, 9]]

/-- The finite witnesses at indices 112 through 127. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart07 : Fin 16 → (Fin 4 → ℤ) :=
  ![![4, -22, -24, 1], ![-5, -20, -26, 1], ![-12, -24, -26, 1], ![-11, -14, -27, 1],
    ![21, -28, -14, 7], ![-9, -18, -27, 1], ![4, -26, -24, 1], ![-3, -34, -23, 1],
    ![-9, -15, -27, 3], ![-3, -14, -27, 1], ![3, -16, -26, 1], ![-13, -25, -27, 1],
    ![-11, -16, -28, 1], ![-1, -18, -27, 1], ![-11, -20, -28, 1], ![-7, -18, -28, 1]]

/-- The finite witnesses at indices 128 through 143. -/
def oneOneFiveNeighborUpgradeRepresentative071WitnessPart08 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-5, -30, -26, 1], ![12, -18, -24, 3], ![-11, -24, -28, 1], ![4, -24, -26, 1],
    ![-11, -30, -27, 1], ![-11, -16, -29, 1], ![5, -25, -25, 5], ![19, 0, 0, 19],
    ![-11, -28, -28, 1], ![0, -20, -28, 1], ![0, -36, -24, 3], ![3, -25, -27, 1],
    ![-5, -21, -29, 1], ![-7, -24, -29, 1], ![-12, -16, -30, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 071. -/
def oneOneFiveNeighborUpgradeRepresentative071Witnesses : Fin 144 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative071WitnessPart00
        oneOneFiveNeighborUpgradeRepresentative071WitnessPart01)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative071WitnessPart02
        oneOneFiveNeighborUpgradeRepresentative071WitnessPart03))
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative071WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative071WitnessPart05)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative071WitnessPart06
        (Fin.append
          oneOneFiveNeighborUpgradeRepresentative071WitnessPart07
          oneOneFiveNeighborUpgradeRepresentative071WitnessPart08)))

theorem oneOneFiveNeighborUpgradeRepresentative071_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (3, 4, 8) 2290
      oneOneFiveNeighborUpgradeRepresentative071Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 071. -/
def oneOneFiveNeighborUpgradeRepresentative071 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (3, 4, 8)
  valid := by decide +kernel
  coefficient := 2290
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 11], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative071Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative071_checked

/-- The one one five neighbor upgrade representatives 08 data used in the quadratic-form
certificates.
-/
def oneOneFiveNeighborUpgradeRepresentatives08 :
    Fin 8 → OneOneFiveNeighborUpgradeCertificate :=
  ![oneOneFiveNeighborUpgradeRepresentative064,
    oneOneFiveNeighborUpgradeRepresentative065,
    oneOneFiveNeighborUpgradeRepresentative066,
    oneOneFiveNeighborUpgradeRepresentative067,
    oneOneFiveNeighborUpgradeRepresentative068,
    oneOneFiveNeighborUpgradeRepresentative069,
    oneOneFiveNeighborUpgradeRepresentative070,
    oneOneFiveNeighborUpgradeRepresentative071]

end Freely290
