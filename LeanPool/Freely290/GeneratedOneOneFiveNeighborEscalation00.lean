/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationCore

/-! # Checked candidate-four extensions 0 through 7
-/


@[expose] public section

namespace Freely290

/-- The checked finite certificate for representative 000. -/
def oneOneFiveNeighborUpgradeRepresentative000 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (0, 2, 8)
  valid := by decide +kernel
  coefficient := 10
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 23], ![0, 1, 0, 13], ![0, 0, 1, 6], ![0, 0, 0, 10]]
  tail_checked := by decide +kernel
  witnesses := ![![3, -1, 0, 1]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 001. -/
def oneOneFiveNeighborUpgradeRepresentative001 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (0, 2, 9)
  valid := by decide +kernel
  coefficient := 15
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 11], ![0, 1, 0, 6], ![0, 0, 1, 2], ![0, 0, 0, 5]]
  tail_checked := by decide +kernel
  witnesses := ![![2, 0, -1, 1]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 002. -/
def oneOneFiveNeighborUpgradeRepresentative002 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (0, 2, 10)
  valid := by decide +kernel
  coefficient := 90
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 21], ![0, 1, 0, 11], ![0, 0, 1, 2], ![0, 0, 0, 10]]
  tail_checked := by decide +kernel
  witnesses :=
    ![![3, -1, 0, 1], ![1, -3, -2, 1], ![1, -5, -2, 1], ![9, -3, 0, 3], ![0, -6, -4, 1],
      ![4, -6, -4, 1]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 003. -/
def oneOneFiveNeighborUpgradeRepresentative003 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (0, 2, 11)
  valid := by decide +kernel
  coefficient := 1
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  tail_checked := by decide +kernel
  witnesses := ![![0, 0, 0, 0]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 004. -/
def oneOneFiveNeighborUpgradeRepresentative004 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (0, 3, 7)
  valid := by decide +kernel
  coefficient := 210
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 47], ![0, 1, 0, 17], ![0, 0, 1, 14], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses :=
    ![![4, 0, 0, 1], ![2, -2, -2, 1], ![2, -2, -3, 1], ![12, 0, 0, 3], ![4, -7, -2, 1],
      ![0, -4, -5, 1], ![4, -2, -5, 1], ![0, -8, -5, 1], ![0, -7, -6, 1], ![20, 0, 0, 5],
      ![4, -10, -5, 1], ![6, -7, -6, 1], ![6, -6, -6, 3], ![0, 0, 0, 0]]
  checked := by decide +kernel

/-- The checked finite certificate for representative 005. -/
def oneOneFiveNeighborUpgradeRepresentative005 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (0, 3, 8)
  valid := by decide +kernel
  coefficient := 18
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 9], ![0, 1, 0, 3], ![0, 0, 1, 2], ![0, 0, 0, 4]]
  tail_checked := by decide +kernel
  witnesses := ![![4, 0, 0, 1], ![0, 0, 0, 0]]
  checked := by decide +kernel

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative006WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, 0, -1, 1], ![2, -3, -2, 1], ![1, -4, -3, 1], ![6, 0, -3, 3], ![4, -4, -4, 1],
    ![6, -3, -4, 1], ![0, -3, -6, 1], ![5, -6, -5, 1], ![8, -8, -3, 1], ![10, 0, -5, 5],
    ![1, -8, -7, 1], ![2, -11, -6, 1], ![6, -9, -6, 3], ![4, -10, -7, 1], ![1, -4, -9, 1],
    ![1, -8, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative006WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, -12, -8, 1], ![0, -6, -10, 1], ![14, 0, -7, 7], ![-2, -11, -10, 1], ![6, -10, -9, 1],
    ![3, -12, -9, 3], ![0, -10, -11, 1], ![1, -16, -9, 1], ![-2, -8, -12, 1],
    ![4, -14, -10, 1], ![-4, -12, -12, 1], ![0, -12, -12, 1], ![-2, -8, -13, 1],
    ![-4, -15, -12, 1], ![18, 0, -9, 9], ![2, -10, -13, 1]]

/-- The finite witnesses at indices 32 through 38. -/
def oneOneFiveNeighborUpgradeRepresentative006WitnessPart02 : Fin 7 → (Fin 4 → ℤ) :=
  ![![10, -16, -9, 1], ![-4, -11, -14, 1], ![10, -15, -10, 5], ![-2, -19, -12, 1],
    ![2, -11, -14, 1], ![-4, -10, -15, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 006. -/
def oneOneFiveNeighborUpgradeRepresentative006Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  Fin.append
    oneOneFiveNeighborUpgradeRepresentative006WitnessPart00
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative006WitnessPart01
      oneOneFiveNeighborUpgradeRepresentative006WitnessPart02)

theorem oneOneFiveNeighborUpgradeRepresentative006_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (0, 3, 9) 610
      oneOneFiveNeighborUpgradeRepresentative006Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 006. -/
def oneOneFiveNeighborUpgradeRepresentative006 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (0, 3, 9)
  valid := by decide +kernel
  coefficient := 610
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 43], ![0, 1, 0, 13], ![0, 0, 1, 6], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative006Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative006_checked

/-- The finite witnesses at indices 0 through 15. -/
def oneOneFiveNeighborUpgradeRepresentative007WitnessPart00 : Fin 16 → (Fin 4 → ℤ) :=
  ![![2, -1, -1, 1], ![4, -1, -2, 1], ![4, -1, -3, 1], ![6, -3, -3, 3], ![1, -3, -5, 1],
    ![0, -8, -4, 1], ![0, -5, -6, 1], ![1, -9, -5, 1], ![0, -5, -7, 1], ![10, -5, -5, 5],
    ![-2, -4, -8, 1], ![0, -7, -8, 1], ![12, -3, -6, 3], ![4, -7, -8, 1], ![1, -7, -9, 1],
    ![1, -9, -9, 1]]

/-- The finite witnesses at indices 16 through 31. -/
def oneOneFiveNeighborUpgradeRepresentative007WitnessPart01 : Fin 16 → (Fin 4 → ℤ) :=
  ![![6, -15, -4, 1], ![-2, -9, -10, 1], ![14, -7, -7, 7], ![-3, -5, -11, 1], ![-3, -9, -11, 1],
    ![12, -3, -9, 3], ![0, -11, -11, 1], ![-4, -8, -12, 1], ![0, -8, -12, 1],
    ![2, -7, -12, 1], ![0, -15, -11, 1], ![-2, -7, -13, 1], ![-3, -17, -11, 1],
    ![1, -9, -13, 1], ![18, -9, -9, 9], ![-4, -8, -14, 1]]

/-- The finite witnesses at indices 32 through 43. -/
def oneOneFiveNeighborUpgradeRepresentative007WitnessPart02 : Fin 12 → (Fin 4 → ℤ) :=
  ![![-2, -15, -13, 1], ![8, -17, -10, 1], ![20, -5, -10, 5], ![0, -13, -14, 1],
    ![-3, -9, -15, 1], ![-2, -16, -14, 1], ![-3, -13, -15, 1], ![3, -9, -15, 3],
    ![0, -23, -11, 1], ![-6, -11, -16, 1], ![-2, -11, -16, 1], ![0, 0, 0, 0]]

/-- The complete checked witness vector for representative 007. -/
def oneOneFiveNeighborUpgradeRepresentative007Witnesses : Fin 44 → (Fin 4 → ℤ) :=
  Fin.append
    oneOneFiveNeighborUpgradeRepresentative007WitnessPart00
    (Fin.append
      oneOneFiveNeighborUpgradeRepresentative007WitnessPart01
      oneOneFiveNeighborUpgradeRepresentative007WitnessPart02)

theorem oneOneFiveNeighborUpgradeRepresentative007_checked :
    oneOneFiveNeighborUpgradeWitnessCheck (0, 3, 10) 690
      oneOneFiveNeighborUpgradeRepresentative007Witnesses = true := by decide +kernel

/-- The checked finite certificate for representative 007. -/
def oneOneFiveNeighborUpgradeRepresentative007 : OneOneFiveNeighborUpgradeCertificate
    where
  code := (0, 3, 10)
  valid := by decide +kernel
  coefficient := 690
  positive := by decide +kernel
  sixteen_not_dvd := by decide +kernel
  orthogonal := ![![1, 0, 0, 41], ![0, 1, 0, 11], ![0, 0, 1, 2], ![0, 0, 0, 20]]
  tail_checked := by decide +kernel
  witnesses := oneOneFiveNeighborUpgradeRepresentative007Witnesses
  checked := oneOneFiveNeighborUpgradeRepresentative007_checked

/-- The one one five neighbor upgrade representatives 00 data used in the quadratic-form
certificates.
-/
def oneOneFiveNeighborUpgradeRepresentatives00 :
    Fin 8 → OneOneFiveNeighborUpgradeCertificate :=
  ![oneOneFiveNeighborUpgradeRepresentative000,
    oneOneFiveNeighborUpgradeRepresentative001,
    oneOneFiveNeighborUpgradeRepresentative002,
    oneOneFiveNeighborUpgradeRepresentative003,
    oneOneFiveNeighborUpgradeRepresentative004,
    oneOneFiveNeighborUpgradeRepresentative005,
    oneOneFiveNeighborUpgradeRepresentative006,
    oneOneFiveNeighborUpgradeRepresentative007]

end Freely290
