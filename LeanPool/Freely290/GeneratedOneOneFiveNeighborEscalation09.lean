/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationCore

/-! # Checked candidate-four extensions 72 through 79
-/


@[expose] public section

namespace Freely290

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative072WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -3, -1, 1], ![1, -3, -2, 1], ![0, 0, 0, 3], ![-1, -6, -3, 1],
    ![1, -7, -3, 1], ![5, -7, -2, 1], ![-1, -6, -5, 1], ![-2, -8, -5, 1], ![0, 0, 0, 5],
    ![0, -10, -5, 1], ![-2, -5, -7, 1], ![0, -9, -3, 3], ![-1, -9, -7, 1], ![-2, -6, -8, 1],
    ![0, -11, -7, 1]]

/-- The finite witnesses at indices 16 through 27. -/
def oneOneFiveNeighborUpgradeRepresentative072WitnessPart01 : Fin 12 → (Fin 4 → ℤ) :=
  ![![-2, -10, -8, 1], ![-4, -7, -9, 1], ![0, 0, 0, 7], ![-3, -15, -7, 1], ![-5, -5, -10, 1],
    ![3, -9, -6, 3], ![-1, -9, -10, 1], ![-1, -14, -9, 1], ![-4, -7, -11, 1],
    ![-5, -10, -11, 1], ![-3, -11, -11, 1], ![3, -15, -9, 1]]

/-- The complete checked witness vector for representative 072. -/
def oneOneFiveNeighborUpgradeRepresentative072Witnesses : Fin 28 → (Fin 4 → ℤ) :=
  Fin.append
    oneOneFiveNeighborUpgradeRepresentative072WitnessPart00
    oneOneFiveNeighborUpgradeRepresentative072WitnessPart01

theorem oneOneFiveNeighborUpgradeRepresentative072_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (4, 4, 1) 110
      oneOneFiveNeighborUpgradeRepresentative072Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 072. -/
def oneOneFiveNeighborUpgradeRepresentative072 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (4, 4, 1)
  valid := by decide +kernel
  coefficient := 110
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 7], ![0, 1, 0, 7], ![0, 0, 1, 14], ![0, 0, 0, 10]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative072Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative072_checked

/-- The checked finite certificate for representative 073. -/
def oneOneFiveNeighborUpgradeRepresentative073 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (4, 4, 2)
  valid := by decide +kernel
  coefficient := 60
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 3], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 5]]
  tail_checked := by decide +kernel
  witnesses := ![![0, 0, 0, 1], ![0, -4, 0, 1], ![0, -4, -2, 1], ![0, 0, 0, 3]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 074. -/
def oneOneFiveNeighborUpgradeRepresentative074 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (4, 4, 3)
  valid := by decide +kernel
  coefficient := 14
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 2]]
  tail_checked := by decide +kernel
  witnesses := ![![0, 0, 0, 1], ![1, -3, -1, 1], ![3, -4, -1, 1], ![0, 0, 0, 3]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative075WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -4, 0, 1], ![4, -4, 0, 1], ![0, 0, 0, 3], ![0, -4, -4, 1],
    ![4, -8, 0, 1], ![0, -8, -4, 1], ![1, -9, -2, 2], ![4, -8, -4, 1], ![0, 0, 0, 5],
    ![0, -12, -4, 1], ![-1, -7, -6, 2], ![0, -12, 0, 3], ![-4, -8, -8, 1], ![0, -8, -8, 1],
    ![-1, -15, -2, 2]]

/-- The finite witnesses at indices 16 through 27. -/
def oneOneFiveNeighborUpgradeRepresentative075WitnessPart01 : Fin 12 → (Fin 4 → ℤ) :=
  ![![-4, -12, -8, 1], ![0, -12, -8, 1], ![0, 0, 0, 7], ![-1, -15, -6, 2], ![4, -12, -8, 1],
    ![12, -12, 0, 3], ![0, -16, -8, 1], ![-3, -9, -10, 2], ![0, -20, -4, 1],
    ![4, -16, -8, 1], ![-4, -8, -12, 1], ![7, -19, -2, 2]]

/-- The complete checked witness vector for representative 075. -/
def oneOneFiveNeighborUpgradeRepresentative075Witnesses : Fin 28 → (Fin 4 → ℤ) :=
  Fin.append
    oneOneFiveNeighborUpgradeRepresentative075WitnessPart00
    oneOneFiveNeighborUpgradeRepresentative075WitnessPart01

theorem oneOneFiveNeighborUpgradeRepresentative075_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (4, 4, 4) 110
      oneOneFiveNeighborUpgradeRepresentative075Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 075. -/
def oneOneFiveNeighborUpgradeRepresentative075 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (4, 4, 4)
  valid := by decide +kernel
  coefficient := 110
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 2], ![0, 1, 0, 2], ![0, 0, 1, 4], ![0, 0, 0, 5]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative075Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative075_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative076WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, -1, -2, 1], ![-1, -2, -3, 1], ![0, 0, 0, 3], ![0, -7, -3, 1],
    ![-2, -4, -5, 1], ![0, -6, -5, 1], ![-3, -5, -6, 1], ![-1, -7, -6, 1], ![0, 0, 0, 5],
    ![1, -9, -6, 1], ![-2, -9, -7, 1], ![-3, -3, -6, 3], ![-3, -13, -6, 1],
    ![-2, -10, -8, 1], ![-1, -13, -7, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative076WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-2, -9, -9, 1], ![-4, -11, -9, 1], ![0, 0, 0, 7], ![-3, -13, -9, 1], ![-3, -11, -10, 1],
    ![-3, -6, -9, 3], ![1, -11, -10, 1], ![-4, -11, -11, 1], ![-3, -12, -11, 1],
    ![-6, -8, -12, 1], ![-4, -10, -12, 1], ![-6, -12, -12, 1], ![-2, -12, -12, 1],
    ![-6, -8, -13, 1], ![0, 0, 0, 9], ![-6, -16, -12, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative076WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-2, -12, -13, 1], ![3, -22, -7, 1], ![-5, -5, -10, 5], ![0, -14, -13, 1],
    ![0, -15, -13, 1], ![-2, -17, -13, 1], ![-7, -8, -15, 1], ![0, -21, -9, 3],
    ![-6, -13, -15, 1], ![-5, -14, -15, 1], ![-6, -21, -13, 1], ![-8, -8, -16, 1],
    ![-8, -12, -16, 1], ![0, 0, 0, 11], ![0, -16, -15, 1], ![-8, -16, -16, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative076WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-6, -12, -15, 3], ![-3, -20, -15, 1], ![-6, -13, -17, 1], ![-8, -15, -17, 1],
    ![-7, -16, -17, 1], ![-7, -17, -17, 1], ![-9, -9, -18, 1], ![-9, -13, -18, 1],
    ![-5, -13, -18, 1], ![0, -18, -15, 3], ![-9, -17, -18, 1], ![-5, -10, -15, 5],
    ![-9, -10, -19, 1], ![-4, -22, -17, 1], ![-8, -15, -19, 1], ![0, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative076WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-5, -21, -18, 1], ![-1, -23, -17, 1], ![-9, -15, -18, 3], ![-7, -7, -14, 7],
    ![-2, -18, -19, 1], ![-6, -21, -19, 1], ![-9, -25, -18, 1], ![-5, -22, -19, 1],
    ![3, -21, -18, 1], ![-10, -12, -21, 1], ![-8, -14, -21, 1], ![-3, -21, -18, 3],
    ![-6, -16, -21, 1], ![-9, -26, -19, 1], ![2, -22, -19, 1], ![-4, -18, -21, 1]]

/-- The finite witnesses at indices 80 through 95. -/
def oneOneFiveNeighborUpgradeRepresentative076WitnessPart05 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-11, -13, -22, 1], ![-9, -15, -22, 1], ![-11, -17, -22, 1], ![-7, -17, -22, 1],
    ![0, 0, 0, 15], ![-7, -24, -21, 1], ![-11, -21, -22, 1], ![-11, -12, -23, 1],
    ![-9, -26, -21, 1], ![-10, -17, -23, 1], ![-9, -18, -23, 1], ![-5, -23, -22, 1],
    ![-11, -25, -22, 1], ![3, -27, -18, 3], ![-10, -22, -23, 1], ![-10, -14, -24, 1]]

/-- The finite witnesses at indices 96 through 111. -/
def oneOneFiveNeighborUpgradeRepresentative076WitnessPart06 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-8, -23, -23, 1], ![-10, -18, -24, 1], ![-7, -24, -23, 1], ![-6, -18, -24, 1],
    ![-11, -29, -22, 1], ![-10, -22, -24, 1], ![-6, -27, -21, 3], ![-6, -22, -24, 1],
    ![-10, -17, -25, 1], ![-12, -19, -25, 1], ![-11, -20, -25, 1], ![-11, -21, -25, 1],
    ![0, 0, 0, 17], ![0, -35, -15, 5], ![-9, -23, -25, 1], ![-9, -9, -18, 9]]

/-- The finite witnesses at indices 112 through 127. -/
def oneOneFiveNeighborUpgradeRepresentative076WitnessPart07 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-7, -31, -23, 1], ![-11, -19, -26, 1], ![-7, -25, -25, 1], ![-7, -19, -26, 1],
    ![-7, -14, -21, 7], ![-11, -23, -26, 1], ![-5, -35, -22, 1], ![-13, -14, -27, 1],
    ![-9, -39, -18, 3], ![-12, -19, -27, 1], ![-11, -20, -27, 1], ![-11, -27, -26, 1],
    ![-8, -39, -21, 1], ![-11, -23, -27, 1], ![-12, -24, -27, 1], ![-6, -22, -27, 1]]

/-- The complete checked witness vector for representative 076. -/
def oneOneFiveNeighborUpgradeRepresentative076Witnesses : Fin 128 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative076WitnessPart00
        oneOneFiveNeighborUpgradeRepresentative076WitnessPart01)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative076WitnessPart02
        oneOneFiveNeighborUpgradeRepresentative076WitnessPart03))
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative076WitnessPart04
        oneOneFiveNeighborUpgradeRepresentative076WitnessPart05)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative076WitnessPart06
        oneOneFiveNeighborUpgradeRepresentative076WitnessPart07))

theorem oneOneFiveNeighborUpgradeRepresentative076_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (4, 4, 5) 510
      oneOneFiveNeighborUpgradeRepresentative076Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 076. -/
def oneOneFiveNeighborUpgradeRepresentative076 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (4, 4, 5)
  valid := by decide +kernel
  coefficient := 510
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 3], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 10]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative076Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative076_checked

/-- The checked finite certificate for representative 077. -/
def oneOneFiveNeighborUpgradeRepresentative077 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (4, 4, 6)
  valid := by decide +kernel
  coefficient := 140
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 5]]
  tail_checked := by decide +kernel
  witnesses :=
    ![![0, 0, 0, 1], ![0, -2, -2, 1], ![2, -4, -2, 1], ![0, 0, 0, 3], ![-2, -6, -4, 1],
      ![2, -6, -4, 1], ![0, -10, -2, 1], ![-2, -6, -6, 1], ![-2, -8, -6, 1]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, -3, -2, 1], ![-1, -4, -3, 1], ![0, 0, 0, 3], ![0, -6, -4, 1],
    ![-2, -6, -5, 1], ![-3, -3, -6, 1], ![-3, -7, -6, 1], ![1, -7, -6, 1], ![0, 0, 0, 5],
    ![-3, -9, -7, 1], ![-2, -6, -8, 1], ![-3, -9, -6, 3], ![-2, -10, -8, 1],
    ![-4, -8, -9, 1], ![2, -10, -8, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-3, -11, -9, 1], ![1, -10, -9, 1], ![0, 0, 0, 7], ![-3, -14, -9, 1], ![-5, -8, -11, 1],
    ![-3, -12, -9, 3], ![1, -15, -9, 1], ![-2, -12, -11, 1], ![5, -17, -7, 1],
    ![0, -13, -11, 1], ![-2, -15, -11, 1], ![6, -15, -9, 1], ![-6, -10, -13, 1],
    ![-1, -20, -9, 1], ![0, 0, 0, 9], ![-1, -12, -13, 1]]

/-- The finite witnesses at indices 32 through 47. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart02 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-5, -9, -14, 1], ![-5, -16, -13, 1], ![-5, -15, -10, 5], ![-3, -21, -11, 1],
    ![-1, -13, -14, 1], ![-6, -11, -15, 1], ![-7, -13, -15, 1], ![0, -18, -12, 3],
    ![-5, -15, -15, 1], ![-8, -8, -16, 1], ![-8, -12, -16, 1], ![-4, -12, -16, 1],
    ![-5, -21, -14, 1], ![0, 0, 0, 11], ![-4, -16, -16, 1], ![-8, -12, -17, 1]]

/-- The finite witnesses at indices 48 through 63. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart03 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-6, -18, -15, 3], ![-7, -15, -17, 1], ![-3, -14, -17, 1], ![-4, -16, -17, 1],
    ![-9, -11, -18, 1], ![-7, -13, -18, 1], ![-9, -15, -18, 1], ![-5, -15, -18, 1],
    ![-7, -17, -18, 1], ![-9, -9, -18, 3], ![-9, -12, -19, 1], ![-5, -20, -15, 5],
    ![2, -19, -17, 1], ![-6, -16, -19, 1], ![-1, -19, -18, 1], ![0, 0, 0, 13]]

/-- The finite witnesses at indices 64 through 79. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart04 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-10, -12, -20, 1], ![-8, -14, -20, 1], ![-9, -21, -18, 3], ![-7, -21, -14, 7],
    ![-8, -18, -20, 1], ![-9, -23, -19, 1], ![-10, -20, -20, 1], ![-10, -14, -21, 1],
    ![-5, -24, -19, 1], ![-9, -17, -21, 1], ![-5, -16, -21, 1], ![3, -21, -18, 3],
    ![-9, -20, -21, 1], ![-11, -11, -22, 1], ![-11, -15, -22, 1], ![-7, -15, -22, 1]]

/-- The finite witnesses at indices 80 through 95. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart05 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-10, -23, -21, 1], ![-11, -19, -22, 1], ![-7, -19, -22, 1], ![-2, -22, -21, 1],
    ![0, 0, 0, 15], ![-10, -15, -23, 1], ![-11, -17, -23, 1], ![-7, -23, -22, 1],
    ![-9, -19, -23, 1], ![-9, -20, -23, 1], ![-3, -23, -22, 1], ![-11, -22, -23, 1],
    ![-10, -14, -24, 1], ![-9, -27, -21, 3], ![-10, -18, -24, 1], ![-5, -23, -23, 1]]

/-- The finite witnesses at indices 96 through 111. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart06 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-6, -18, -24, 1], ![-3, -27, -22, 1], ![-10, -22, -24, 1], ![-4, -25, -23, 1],
    ![-12, -16, -25, 1], ![-6, -27, -23, 1], ![-6, -18, -24, 3], ![-7, -18, -25, 1],
    ![-8, -20, -25, 1], ![-11, -22, -25, 1], ![-6, -26, -24, 1], ![1, -26, -23, 1],
    ![0, 0, 0, 17], ![0, -30, -20, 5], ![-2, -26, -24, 1], ![-9, -27, -18, 9]]

/-- The finite witnesses at indices 112 through 127. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart07 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-4, -24, -25, 1], ![-2, -23, -25, 1], ![-6, -30, -24, 1], ![-9, -28, -25, 1],
    ![-7, -28, -21, 7], ![-12, -18, -27, 1], ![-3, -27, -25, 1], ![-10, -20, -27, 1],
    ![-6, -30, -24, 3], ![-8, -21, -27, 1], ![-10, -23, -27, 1], ![-12, -32, -25, 1],
    ![-12, -25, -27, 1], ![-8, -40, -21, 1], ![-6, -24, -27, 1], ![-13, -27, -27, 1]]

/-- The finite witnesses at indices 128 through 143. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart08 : Fin 16 → (Fin 4 → ℤ) :=
  ![![-7, -26, -27, 1], ![-12, -24, -27, 3], ![-9, -28, -27, 1], ![-11, -29, -27, 1],
    ![1, -31, -25, 1], ![-11, -30, -27, 1], ![-10, -30, -25, 5], ![0, 0, 0, 19],
    ![-13, -21, -29, 1], ![-9, -20, -29, 1], ![6, -30, -24, 3], ![-13, -24, -29, 1],
    ![-11, -38, -25, 1], ![-11, -43, -22, 1], ![-9, -25, -29, 1], ![-13, -17, -30, 1]]

/-- The finite witnesses at indices 144 through 147. -/
def oneOneFiveNeighborUpgradeRepresentative078WitnessPart09 : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, -30, -27, 1], ![-13, -21, -30, 1], ![-6, -26, -29, 1], ![-9, -33, -27, 3]]

/-- The complete checked witness vector for representative 078. -/
def oneOneFiveNeighborUpgradeRepresentative078Witnesses : Fin 148 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative078WitnessPart00
        oneOneFiveNeighborUpgradeRepresentative078WitnessPart01)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative078WitnessPart02
        (Fin.append
          oneOneFiveNeighborUpgradeRepresentative078WitnessPart03
          oneOneFiveNeighborUpgradeRepresentative078WitnessPart04)))
    (Fin.append
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative078WitnessPart05
        oneOneFiveNeighborUpgradeRepresentative078WitnessPart06)
      (Fin.append
        oneOneFiveNeighborUpgradeRepresentative078WitnessPart07
        (Fin.append
          oneOneFiveNeighborUpgradeRepresentative078WitnessPart08
          oneOneFiveNeighborUpgradeRepresentative078WitnessPart09)))

theorem oneOneFiveNeighborUpgradeRepresentative078_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (4, 4, 7) 590
      oneOneFiveNeighborUpgradeRepresentative078Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 078. -/
def oneOneFiveNeighborUpgradeRepresentative078 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (4, 4, 7)
  valid := by decide +kernel
  coefficient := 590
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 10]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative078Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative078_checked

/-- The checked finite certificate for representative 079. -/
def oneOneFiveNeighborUpgradeRepresentative079 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (4, 4, 8)
  valid := by decide +kernel
  coefficient := 6
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  tail_checked := by decide +kernel
  witnesses := ![![0, 0, 0, 1], ![0, -4, 0, 1]]
  checked := by decide +kernel

/-- The one one five neighbor upgrade representatives 09 data used in the quadratic-form
certificates.
-/
def oneOneFiveNeighborUpgradeRepresentatives09 :
    Fin 8 → OneOneFiveNeighborUpgradeCertificate :=
  ![oneOneFiveNeighborUpgradeRepresentative072,
    oneOneFiveNeighborUpgradeRepresentative073,
    oneOneFiveNeighborUpgradeRepresentative074,
    oneOneFiveNeighborUpgradeRepresentative075,
    oneOneFiveNeighborUpgradeRepresentative076,
    oneOneFiveNeighborUpgradeRepresentative077,
    oneOneFiveNeighborUpgradeRepresentative078,
    oneOneFiveNeighborUpgradeRepresentative079]

end Freely290
