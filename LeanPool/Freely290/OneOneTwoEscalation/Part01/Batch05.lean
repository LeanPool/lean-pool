/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch01
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch04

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

/-- The checked finite certificate for representative 165. -/
def oneOneTwoUpgradeRepresentative165 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative165Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative165_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative165Witnesses
  checked := oneOneTwoUpgradeRepresentative165_checked

/-- Escalation code for representative 166. -/
def oneOneTwoUpgradeRepresentative166Code : OneOneTwoUpgradeCode :=
  (9, 12, 16)

/-- Finite witness vectors for representative 166. -/
def oneOneTwoUpgradeRepresentative166Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, -1, -5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative166_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative166Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative166_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative166Code
        oneOneTwoUpgradeRepresentative166Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 166. -/
def oneOneTwoUpgradeRepresentative166 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative166Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative166_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative166Witnesses
  checked := oneOneTwoUpgradeRepresentative166_checked

/-- Escalation code for representative 167. -/
def oneOneTwoUpgradeRepresentative167Code : OneOneTwoUpgradeCode :=
  (9, 12, 17)

/-- Finite witness vectors for representative 167. -/
def oneOneTwoUpgradeRepresentative167Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![-1, 1, -1, 1], ![0, -2, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative167_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative167Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative167_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative167Code
        oneOneTwoUpgradeRepresentative167Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 167. -/
def oneOneTwoUpgradeRepresentative167 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative167Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative167_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative167Witnesses
  checked := oneOneTwoUpgradeRepresentative167_checked

/-- Escalation code for representative 168. -/
def oneOneTwoUpgradeRepresentative168Code : OneOneTwoUpgradeCode :=
  (9, 13, 10)

/-- Finite witness vectors for representative 168. -/
def oneOneTwoUpgradeRepresentative168Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, -2, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative168_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative168Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative168_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative168Code
        oneOneTwoUpgradeRepresentative168Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 168. -/
def oneOneTwoUpgradeRepresentative168 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative168Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative168_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative168Witnesses
  checked := oneOneTwoUpgradeRepresentative168_checked

/-- Escalation code for representative 169. -/
def oneOneTwoUpgradeRepresentative169Code : OneOneTwoUpgradeCode :=
  (9, 13, 11)

/-- Finite witness vectors for representative 169. -/
def oneOneTwoUpgradeRepresentative169Witnesses : Fin 16 → (Fin 4 → ℤ) :=
  ![![-1, -3, 2, 1], ![-1, 1, 2, 1], ![-1, 3, -2, 1], ![0, 3, 3, 1], ![-1, 5, 2, 1],
    ![2, 3, -5, 1], ![-1, -2, 7, 1], ![-1, 8, -1, 1], ![0, -2, 8, 1], ![-1, -2, -9, 1],
    ![-1, 10, -1, 1], ![-1, 6, 7, 1], ![-1, 4, -9, 1], ![0, 5, -9, 1], ![-1, 6, -9, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative169_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative169Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative169_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative169Code
        oneOneTwoUpgradeRepresentative169Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 169. -/
def oneOneTwoUpgradeRepresentative169 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative169Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative169_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative169Witnesses
  checked := oneOneTwoUpgradeRepresentative169_checked

/-- Escalation code for representative 170. -/
def oneOneTwoUpgradeRepresentative170Code : OneOneTwoUpgradeCode :=
  (9, 13, 12)

/-- Finite witness vectors for representative 170. -/
def oneOneTwoUpgradeRepresentative170Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -4, 1], ![0, -2, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative170_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative170Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative170_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative170Code
        oneOneTwoUpgradeRepresentative170Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 170. -/
def oneOneTwoUpgradeRepresentative170 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative170Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative170_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative170Witnesses
  checked := oneOneTwoUpgradeRepresentative170_checked

/-- Escalation code for representative 171. -/
def oneOneTwoUpgradeRepresentative171Code : OneOneTwoUpgradeCode :=
  (9, 13, 13)

/-- Finite witness vectors for representative 171. -/
def oneOneTwoUpgradeRepresentative171Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![-1, -2, -3, 1], ![0, 1, -3, 1], ![0, 3, 1, 1], ![-1, -1, -6, 1], ![-1, 0, 5, 1],
    ![-1, -3, 6, 1], ![-1, 1, 6, 1], ![0, 8, 0, 1], ![2, 2, -8, 1], ![-1, 5, 6, 1],
    ![-1, -3, -10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative171_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative171Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative171_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative171Code
        oneOneTwoUpgradeRepresentative171Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 171. -/
def oneOneTwoUpgradeRepresentative171 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative171Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative171_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative171Witnesses
  checked := oneOneTwoUpgradeRepresentative171_checked

/-- Escalation code for representative 172. -/
def oneOneTwoUpgradeRepresentative172Code : OneOneTwoUpgradeCode :=
  (9, 13, 14)

/-- Finite witness vectors for representative 172. -/
def oneOneTwoUpgradeRepresentative172Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative172_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative172Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative172_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative172Code
        oneOneTwoUpgradeRepresentative172Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 172. -/
def oneOneTwoUpgradeRepresentative172 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative172Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative172_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative172Witnesses
  checked := oneOneTwoUpgradeRepresentative172_checked

/-- Escalation code for representative 173. -/
def oneOneTwoUpgradeRepresentative173Code : OneOneTwoUpgradeCode :=
  (9, 13, 15)

/-- Finite witness vectors for representative 173. -/
def oneOneTwoUpgradeRepresentative173Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, -2, -5, 1], ![-1, -3, -6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative173_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative173Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative173_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative173Code
        oneOneTwoUpgradeRepresentative173Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 173. -/
def oneOneTwoUpgradeRepresentative173 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative173Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative173_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative173Witnesses
  checked := oneOneTwoUpgradeRepresentative173_checked

/-- Escalation code for representative 174. -/
def oneOneTwoUpgradeRepresentative174Code : OneOneTwoUpgradeCode :=
  (9, 14, 10)

/-- Finite witness vectors for representative 174. -/
def oneOneTwoUpgradeRepresentative174Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative174_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative174Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative174_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative174Code
        oneOneTwoUpgradeRepresentative174Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 174. -/
def oneOneTwoUpgradeRepresentative174 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative174Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative174_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative174Witnesses
  checked := oneOneTwoUpgradeRepresentative174_checked

/-- Escalation code for representative 175. -/
def oneOneTwoUpgradeRepresentative175Code : OneOneTwoUpgradeCode :=
  (9, 14, 11)

/-- Finite witness vectors for representative 175. -/
def oneOneTwoUpgradeRepresentative175Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![-1, 0, -1, 1], ![0, -3, -4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative175_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative175Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative175_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative175Code
        oneOneTwoUpgradeRepresentative175Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 175. -/
def oneOneTwoUpgradeRepresentative175 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative175Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative175_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative175Witnesses
  checked := oneOneTwoUpgradeRepresentative175_checked

/-- Escalation code for representative 176. -/
def oneOneTwoUpgradeRepresentative176Code : OneOneTwoUpgradeCode :=
  (9, 14, 12)

/-- Finite witness vectors for representative 176. -/
def oneOneTwoUpgradeRepresentative176Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative176_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative176Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative176_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative176Code
        oneOneTwoUpgradeRepresentative176Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 176. -/
def oneOneTwoUpgradeRepresentative176 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative176Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative176_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative176Witnesses
  checked := oneOneTwoUpgradeRepresentative176_checked

/-- Escalation code for representative 177. -/
def oneOneTwoUpgradeRepresentative177Code : OneOneTwoUpgradeCode :=
  (10, 10, 10)

/-- Finite witness vectors for representative 177. -/
def oneOneTwoUpgradeRepresentative177Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![-1, 0, 1, 1], ![-1, 0, 3, 1], ![0, 0, 4, 1], ![-1, 0, 5, 1], ![1, 2, 5, 1],
    ![-1, 2, 6, 1], ![-1, 0, 7, 1], ![0, 5, 6, 1], ![-1, 10, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative177_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative177Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative177_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative177Code
        oneOneTwoUpgradeRepresentative177Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 177. -/
def oneOneTwoUpgradeRepresentative177 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative177Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative177_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative177Witnesses
  checked := oneOneTwoUpgradeRepresentative177_checked

/-- Escalation code for representative 178. -/
def oneOneTwoUpgradeRepresentative178Code : OneOneTwoUpgradeCode :=
  (10, 10, 11)

/-- Finite witness vectors for representative 178. -/
def oneOneTwoUpgradeRepresentative178Witnesses : Fin 38 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, 3, 0, 1], ![-1, -1, 4, 1], ![-1, 5, 2, 1], ![-1, 0, -6, 1],
    ![-1, 1, 6, 1], ![-1, 7, -4, 1], ![-1, 9, -2, 1], ![-1, 2, -8, 1], ![-1, 2, 8, 1],
    ![0, 5, -8, 1], ![0, 5, 8, 1], ![-1, 1, -10, 1], ![-1, 0, 10, 1], ![0, 8, 8, 1],
    ![1, 13, -4, 1], ![-1, 12, 6, 1], ![-1, -1, -12, 1], ![-1, 11, 8, 1], ![-1, 15, 4, 1],
    ![0, 10, -10, 1], ![0, 15, -6, 1], ![-1, 6, 12, 1], ![-1, 7, 12, 1], ![0, 9, -12, 1],
    ![1, 3, -14, 1], ![-1, 5, -14, 1], ![-1, 4, 14, 1], ![0, 7, -14, 1], ![-1, 8, -14, 1],
    ![0, 12, 12, 1], ![-1, 18, -8, 1], ![-1, 3, -16, 1], ![-1, 17, -10, 1],
    ![-1, 3, 16, 1], ![0, 11, 14, 1], ![-1, 22, -4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative178_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative178Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative178_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative178Code
        oneOneTwoUpgradeRepresentative178Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 178. -/
def oneOneTwoUpgradeRepresentative178 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative178Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative178_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative178Witnesses
  checked := oneOneTwoUpgradeRepresentative178_checked

/-- Escalation code for representative 179. -/
def oneOneTwoUpgradeRepresentative179Code : OneOneTwoUpgradeCode :=
  (10, 10, 12)

/-- Finite witness vectors for representative 179. -/
def oneOneTwoUpgradeRepresentative179Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![-1, 3, 0, 1], ![-1, 2, -4, 1], ![-1, 2, 4, 1], ![-1, 6, 2, 1],
    ![-1, -1, 6, 1], ![1, 8, -2, 1], ![-1, 6, -6, 1], ![-1, 3, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative179_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative179Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative179_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative179Code
        oneOneTwoUpgradeRepresentative179Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 179. -/
def oneOneTwoUpgradeRepresentative179 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative179Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative179_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative179Witnesses
  checked := oneOneTwoUpgradeRepresentative179_checked

/-- Escalation code for representative 180. -/
def oneOneTwoUpgradeRepresentative180Code : OneOneTwoUpgradeCode :=
  (10, 10, 13)

/-- Finite witness vectors for representative 180. -/
def oneOneTwoUpgradeRepresentative180Witnesses : Fin 34 → (Fin 4 → ℤ) :=
  ![![-1, 0, -2, 1], ![-1, -1, -4, 1], ![0, 3, 2, 1], ![0, 1, 4, 1], ![0, 2, -6, 1],
    ![-1, 4, -6, 1], ![-1, 6, 4, 1], ![-1, 2, -8, 1], ![-1, 5, 6, 1], ![0, 5, -8, 1],
    ![-1, 2, 8, 1], ![-1, 8, 6, 1], ![-1, 12, 2, 1], ![-1, 5, -10, 1], ![0, 6, -10, 1],
    ![0, 2, 10, 1], ![-1, 4, 10, 1], ![0, 15, -2, 1], ![-1, 15, -4, 1], ![-1, 6, -12, 1],
    ![-1, -1, 12, 1], ![-1, 9, 10, 1], ![-1, 1, -14, 1], ![0, 3, -14, 1], ![0, 11, 10, 1],
    ![2, 5, -14, 1], ![-1, 19, 0, 1], ![-1, 0, 14, 1], ![1, 2, 14, 1], ![0, 0, -16, 1],
    ![-1, 3, -16, 1], ![1, 4, -16, 1], ![-1, 20, -6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative180_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative180Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative180_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative180Code
        oneOneTwoUpgradeRepresentative180Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 180. -/
def oneOneTwoUpgradeRepresentative180 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative180Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative180_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative180Witnesses
  checked := oneOneTwoUpgradeRepresentative180_checked

/-- Escalation code for representative 181. -/
def oneOneTwoUpgradeRepresentative181Code : OneOneTwoUpgradeCode :=
  (10, 10, 14)

/-- Finite witness vectors for representative 181. -/
def oneOneTwoUpgradeRepresentative181Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![-1, 1, -1, 1], ![-1, 3, 0, 1], ![-1, 1, 3, 1], ![0, 0, 4, 1], ![-1, 3, 4, 1],
    ![0, 2, 5, 1], ![-1, 4, 5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative181_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative181Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative181_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative181Code
        oneOneTwoUpgradeRepresentative181Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 181. -/
def oneOneTwoUpgradeRepresentative181 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative181Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative181_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative181Witnesses
  checked := oneOneTwoUpgradeRepresentative181_checked

/-- Escalation code for representative 182. -/
def oneOneTwoUpgradeRepresentative182Code : OneOneTwoUpgradeCode :=
  (10, 10, 15)

/-- Finite witness vectors for representative 182. -/
def oneOneTwoUpgradeRepresentative182Witnesses : Fin 26 → (Fin 4 → ℤ) :=
  ![![-1, 1, -2, 1], ![-1, 0, 2, 1], ![1, 2, 2, 1], ![-1, -1, 4, 1], ![-1, 6, -4, 1],
    ![-1, 5, -6, 1], ![-1, 2, -8, 1], ![0, 2, 6, 1], ![-1, 4, 6, 1], ![1, 8, 4, 1],
    ![0, 2, -10, 1], ![-1, 2, 8, 1], ![0, 12, -4, 1], ![-1, 9, 6, 1], ![-1, -1, -12, 1],
    ![-1, 11, -8, 1], ![-1, 9, -10, 1], ![1, 3, 10, 1], ![-1, 5, 10, 1], ![0, 6, 10, 1],
    ![-1, 0, -14, 1], ![-1, 8, 10, 1], ![0, 1, 12, 1], ![2, 2, 12, 1], ![1, 10, 10, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative182_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative182Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative182_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative182Code
        oneOneTwoUpgradeRepresentative182Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 182. -/
def oneOneTwoUpgradeRepresentative182 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative182Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative182_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative182Witnesses
  checked := oneOneTwoUpgradeRepresentative182_checked

/-- Escalation code for representative 183. -/
def oneOneTwoUpgradeRepresentative183Code : OneOneTwoUpgradeCode :=
  (10, 10, 16)

/-- Finite witness vectors for representative 183. -/
def oneOneTwoUpgradeRepresentative183Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![-1, -1, -5, 1], ![-1, -1, 3, 1], ![-1, 6, -1, 1], ![-1, 2, -7, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative183_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative183Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative183_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative183Code
        oneOneTwoUpgradeRepresentative183Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 183. -/
def oneOneTwoUpgradeRepresentative183 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative183Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative183_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative183Witnesses
  checked := oneOneTwoUpgradeRepresentative183_checked

/-- Escalation code for representative 184. -/
def oneOneTwoUpgradeRepresentative184Code : OneOneTwoUpgradeCode :=
  (10, 10, 17)

/-- Finite witness vectors for representative 184. -/
def oneOneTwoUpgradeRepresentative184Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![-1, -1, -4, 1], ![-1, 3, 0, 1], ![-1, 1, -6, 1], ![-1, 4, 2, 1], ![0, 1, 4, 1],
    ![-1, 2, -8, 1], ![1, 7, 2, 1], ![-1, 0, 6, 1], ![-1, 0, -10, 1], ![1, 2, -10, 1],
    ![0, 8, -8, 1], ![0, 11, 2, 1], ![-1, 2, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative184_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative184Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative184_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative184Code
        oneOneTwoUpgradeRepresentative184Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 184. -/
def oneOneTwoUpgradeRepresentative184 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative184Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative184_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative184Witnesses
  checked := oneOneTwoUpgradeRepresentative184_checked

/-- Escalation code for representative 185. -/
def oneOneTwoUpgradeRepresentative185Code : OneOneTwoUpgradeCode :=
  (10, 10, 18)

/-- Finite witness vectors for representative 185. -/
def oneOneTwoUpgradeRepresentative185Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-1, 2, -2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative185_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative185Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative185_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative185Code
        oneOneTwoUpgradeRepresentative185Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 185. -/
def oneOneTwoUpgradeRepresentative185 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative185Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative185_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative185Witnesses
  checked := oneOneTwoUpgradeRepresentative185_checked

/-- Escalation code for representative 186. -/
def oneOneTwoUpgradeRepresentative186Code : OneOneTwoUpgradeCode :=
  (10, 11, 10)

/-- Finite witness vectors for representative 186. -/
def oneOneTwoUpgradeRepresentative186Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![-1, 0, 1, 1], ![-1, 0, 3, 1], ![-1, 4, 1, 1], ![-1, 0, 5, 1], ![0, 4, 4, 1],
    ![-1, 4, 5, 1], ![-1, 0, 7, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative186_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative186Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative186_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative186Code
        oneOneTwoUpgradeRepresentative186Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 186. -/
def oneOneTwoUpgradeRepresentative186 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative186Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative186_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative186Witnesses
  checked := oneOneTwoUpgradeRepresentative186_checked

/-- Escalation code for representative 187. -/
def oneOneTwoUpgradeRepresentative187Code : OneOneTwoUpgradeCode :=
  (10, 11, 11)

/-- Finite witness vectors for representative 187. -/
def oneOneTwoUpgradeRepresentative187Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![-1, -2, -2, 1], ![-1, -1, 3, 1], ![0, -2, 4, 1], ![-1, 1, -5, 1], ![-1, 0, -6, 1],
    ![0, 7, 1, 1], ![-1, 4, -6, 1], ![0, 3, -7, 1], ![1, 8, -4, 1], ![-1, 10, -2, 1],
    ![-1, 8, -6, 1], ![0, 1, 9, 1], ![0, 3, 9, 1], ![-1, 0, 10, 1], ![0, 13, 1, 1],
    ![-1, 4, 10, 1], ![-1, 1, 11, 1], ![-1, 3, 11, 1], ![0, 2, -12, 1], ![-1, 8, 10, 1],
    ![-1, -1, -13, 1], ![0, 6, -12, 1], ![1, -1, 13, 1], ![-1, 5, -13, 1],
    ![-1, 16, -6, 1], ![-1, -2, 14, 1], ![-1, 2, 14, 1], ![0, -1, -15, 1],
    ![0, 17, -7, 1], ![-1, 6, 14, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative187_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative187Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative187_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative187Code
        oneOneTwoUpgradeRepresentative187Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 187. -/
def oneOneTwoUpgradeRepresentative187 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative187Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative187_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative187Witnesses
  checked := oneOneTwoUpgradeRepresentative187_checked

/-- Escalation code for representative 188. -/
def oneOneTwoUpgradeRepresentative188Code : OneOneTwoUpgradeCode :=
  (10, 11, 12)

/-- Finite witness vectors for representative 188. -/
def oneOneTwoUpgradeRepresentative188Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, -2, -2, 1], ![0, 2, -2, 1], ![0, 4, 0, 1], ![1, 4, 2, 1], ![0, 6, -2, 1],
    ![0, -2, 6, 1], ![0, 2, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative188_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative188Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative188_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative188Code
        oneOneTwoUpgradeRepresentative188Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 188. -/
def oneOneTwoUpgradeRepresentative188 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative188Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative188_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative188Witnesses
  checked := oneOneTwoUpgradeRepresentative188_checked

/-- Escalation code for representative 189. -/
def oneOneTwoUpgradeRepresentative189Code : OneOneTwoUpgradeCode :=
  (10, 11, 13)

/-- Finite witness vectors for representative 189. -/
def oneOneTwoUpgradeRepresentative189Witnesses : Fin 27 → (Fin 4 → ℤ) :=
  ![![-1, -1, 1, 1], ![0, -2, -4, 1], ![-1, 4, -2, 1], ![-1, -2, -6, 1], ![-1, 2, -6, 1],
    ![-1, 1, -7, 1], ![-1, 3, -7, 1], ![-1, 6, -6, 1], ![1, 1, 7, 1], ![0, 9, 3, 1],
    ![0, 10, -4, 1], ![2, -2, -10, 1], ![-1, 1, 9, 1], ![-1, 3, 9, 1], ![-1, -2, 10, 1],
    ![-1, 2, 10, 1], ![0, 13, -5, 1], ![0, -1, 11, 1], ![-1, 6, 10, 1], ![-1, 9, 9, 1],
    ![-1, 16, -2, 1], ![0, 2, 12, 1], ![-1, 11, 9, 1], ![-1, 10, 10, 1], ![0, 6, 12, 1],
    ![-1, -1, -15, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative189_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative189Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative189_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative189Code
        oneOneTwoUpgradeRepresentative189Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 189. -/
def oneOneTwoUpgradeRepresentative189 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative189Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative189_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative189Witnesses
  checked := oneOneTwoUpgradeRepresentative189_checked

/-- Escalation code for representative 190. -/
def oneOneTwoUpgradeRepresentative190Code : OneOneTwoUpgradeCode :=
  (10, 11, 14)

/-- Finite witness vectors for representative 190. -/
def oneOneTwoUpgradeRepresentative190Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![-1, -2, 1, 1], ![-1, 2, 1, 1], ![0, 4, 0, 1], ![0, 0, 4, 1], ![-1, -2, 5, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative190_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative190Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative190_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative190Code
        oneOneTwoUpgradeRepresentative190Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 190. -/
def oneOneTwoUpgradeRepresentative190 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative190Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative190_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative190Witnesses
  checked := oneOneTwoUpgradeRepresentative190_checked

/-- Escalation code for representative 191. -/
def oneOneTwoUpgradeRepresentative191Code : OneOneTwoUpgradeCode :=
  (10, 11, 15)

/-- Finite witness vectors for representative 191. -/
def oneOneTwoUpgradeRepresentative191Witnesses : Fin 19 → (Fin 4 → ℤ) :=
  ![![-1, 1, -1, 1], ![-1, 0, 2, 1], ![0, 4, 0, 1], ![-1, 4, 2, 1], ![0, 2, 4, 1],
    ![0, 1, 5, 1], ![-1, -2, 6, 1], ![-1, -1, -9, 1], ![-1, -1, 7, 1], ![-1, -2, -10, 1],
    ![-1, 2, -10, 1], ![-1, 5, 7, 1], ![-1, 7, -9, 1], ![-1, 6, -10, 1], ![0, -2, -12, 1],
    ![-1, 10, 6, 1], ![1, 5, 9, 1], ![2, 2, 10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative191_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative191Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative191_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative191Code
        oneOneTwoUpgradeRepresentative191Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 191. -/
def oneOneTwoUpgradeRepresentative191 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative191Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative191_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative191Witnesses
  checked := oneOneTwoUpgradeRepresentative191_checked

/-- Escalation code for representative 192. -/
def oneOneTwoUpgradeRepresentative192Code : OneOneTwoUpgradeCode :=
  (10, 11, 16)

/-- Finite witness vectors for representative 192. -/
def oneOneTwoUpgradeRepresentative192Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, -2, -5, 1], ![0, -2, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative192_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative192Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative192_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative192Code
        oneOneTwoUpgradeRepresentative192Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 192. -/
def oneOneTwoUpgradeRepresentative192 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative192Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative192_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative192Witnesses
  checked := oneOneTwoUpgradeRepresentative192_checked

/-- Escalation code for representative 193. -/
def oneOneTwoUpgradeRepresentative193Code : OneOneTwoUpgradeCode :=
  (10, 11, 17)

/-- Finite witness vectors for representative 193. -/
def oneOneTwoUpgradeRepresentative193Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![-1, 1, -3, 1], ![-1, -2, 2, 1], ![-1, 2, 2, 1], ![1, 1, 3, 1], ![0, 6, -4, 1],
    ![-1, -1, 5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative193_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative193Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative193_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative193Code
        oneOneTwoUpgradeRepresentative193Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 193. -/
def oneOneTwoUpgradeRepresentative193 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative193Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative193_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative193Witnesses
  checked := oneOneTwoUpgradeRepresentative193_checked

/-- Escalation code for representative 194. -/
def oneOneTwoUpgradeRepresentative194Code : OneOneTwoUpgradeCode :=
  (10, 12, 10)

/-- Finite witness vectors for representative 194. -/
def oneOneTwoUpgradeRepresentative194Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![-1, -2, 2, 1], ![-1, 0, 3, 1], ![0, 0, 4, 1], ![-1, 0, 5, 1], ![-1, -2, 6, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative194_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative194Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative194_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative194Code
        oneOneTwoUpgradeRepresentative194Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 194. -/
def oneOneTwoUpgradeRepresentative194 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative194Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative194_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative194Witnesses
  checked := oneOneTwoUpgradeRepresentative194_checked

/-- Escalation code for representative 195. -/
def oneOneTwoUpgradeRepresentative195Code : OneOneTwoUpgradeCode :=
  (10, 12, 11)

/-- Finite witness vectors for representative 195. -/
def oneOneTwoUpgradeRepresentative195Witnesses : Fin 22 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![0, 1, 2, 1], ![-1, 1, -4, 1], ![-1, 2, 4, 1], ![-1, 0, -6, 1],
    ![0, 2, -6, 1], ![1, 2, 6, 1], ![-1, -2, -8, 1], ![-1, -2, 8, 1], ![0, 3, -8, 1],
    ![-1, 7, 6, 1], ![-1, 10, -4, 1], ![0, 9, -6, 1], ![-1, 0, 10, 1], ![-1, 4, -10, 1],
    ![-1, 11, -6, 1], ![0, 6, -10, 1], ![-1, 7, -10, 1], ![-1, 2, -12, 1],
    ![-1, 1, 12, 1], ![1, 9, -10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative195_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative195Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative195_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative195Code
        oneOneTwoUpgradeRepresentative195Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 195. -/
def oneOneTwoUpgradeRepresentative195 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative195Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative195_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative195Witnesses
  checked := oneOneTwoUpgradeRepresentative195_checked

/-- Escalation code for representative 196. -/
def oneOneTwoUpgradeRepresentative196Code : OneOneTwoUpgradeCode :=
  (10, 12, 12)

/-- Finite witness vectors for representative 196. -/
def oneOneTwoUpgradeRepresentative196Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, -1, -2, 1], ![-1, -2, -4, 1], ![-1, -2, 4, 1], ![-1, 5, 0, 1], ![-1, 1, -6, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative196_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative196Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative196_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative196Code
        oneOneTwoUpgradeRepresentative196Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 196. -/
def oneOneTwoUpgradeRepresentative196 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative196Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative196_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative196Witnesses
  checked := oneOneTwoUpgradeRepresentative196_checked

/-- Escalation code for representative 197. -/
def oneOneTwoUpgradeRepresentative197Code : OneOneTwoUpgradeCode :=
  (10, 12, 13)

/-- Finite witness vectors for representative 197. -/
def oneOneTwoUpgradeRepresentative197Witnesses : Fin 18 → (Fin 4 → ℤ) :=
  ![![-1, 0, -2, 1], ![0, -1, -4, 1], ![-1, 2, -4, 1], ![-1, -1, -6, 1], ![-1, 6, 0, 1],
    ![0, 4, 4, 1], ![-1, -2, -8, 1], ![-1, 3, 6, 1], ![0, 3, -8, 1], ![-1, -2, 8, 1],
    ![1, 6, 6, 1], ![-1, 11, -2, 1], ![-1, 3, -10, 1], ![0, 8, -8, 1], ![-1, -1, 10, 1],
    ![0, 10, 6, 1], ![-1, 1, -12, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative197_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative197Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative197_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative197Code
        oneOneTwoUpgradeRepresentative197Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 197. -/
def oneOneTwoUpgradeRepresentative197 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative197Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative197_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative197Witnesses
  checked := oneOneTwoUpgradeRepresentative197_checked

/-- Escalation code for representative 198. -/
def oneOneTwoUpgradeRepresentative198Code : OneOneTwoUpgradeCode :=
  (10, 12, 14)

/-- Finite witness vectors for representative 198. -/
def oneOneTwoUpgradeRepresentative198Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![-1, -1, 1, 1], ![0, 0, 2, 1], ![-1, 4, -1, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative198_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative198Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative198_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative198Code
        oneOneTwoUpgradeRepresentative198Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 198. -/
def oneOneTwoUpgradeRepresentative198 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative198Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative198_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative198Witnesses
  checked := oneOneTwoUpgradeRepresentative198_checked

/-- Escalation code for representative 199. -/
def oneOneTwoUpgradeRepresentative199Code : OneOneTwoUpgradeCode :=
  (10, 12, 15)

/-- Finite witness vectors for representative 199. -/
def oneOneTwoUpgradeRepresentative199Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![-1, 0, 2, 1], ![-1, 4, -2, 1], ![-1, 5, 0, 1], ![-1, 2, 4, 1],
    ![-1, -2, -8, 1], ![-1, -1, 6, 1], ![0, 3, -8, 1], ![1, 4, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative199_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative199Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative199_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative199Code
        oneOneTwoUpgradeRepresentative199Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 199. -/
def oneOneTwoUpgradeRepresentative199 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative199Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative199_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative199Witnesses
  checked := oneOneTwoUpgradeRepresentative199_checked

/-- Escalation code for representative 200. -/
def oneOneTwoUpgradeRepresentative200Code : OneOneTwoUpgradeCode :=
  (10, 12, 16)

/-- Finite witness vectors for representative 200. -/
def oneOneTwoUpgradeRepresentative200Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-1, -2, 1, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative200_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative200Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative200_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative200Code
        oneOneTwoUpgradeRepresentative200Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 200. -/
def oneOneTwoUpgradeRepresentative200 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative200Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative200_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative200Witnesses
  checked := oneOneTwoUpgradeRepresentative200_checked

/-- Escalation code for representative 201. -/
def oneOneTwoUpgradeRepresentative201Code : OneOneTwoUpgradeCode :=
  (10, 13, 10)

/-- Finite witness vectors for representative 201. -/
def oneOneTwoUpgradeRepresentative201Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![-1, 0, 1, 1], ![-1, 0, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative201_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative201Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative201_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative201Code
        oneOneTwoUpgradeRepresentative201Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 201. -/
def oneOneTwoUpgradeRepresentative201 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative201Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative201_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative201Witnesses
  checked := oneOneTwoUpgradeRepresentative201_checked

/-- Escalation code for representative 202. -/
def oneOneTwoUpgradeRepresentative202Code : OneOneTwoUpgradeCode :=
  (10, 13, 11)

/-- Finite witness vectors for representative 202. -/
def oneOneTwoUpgradeRepresentative202Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![-1, -2, 2, 1], ![0, -1, 3, 1], ![1, -2, 4, 1], ![-1, -1, 5, 1], ![-1, 0, -6, 1],
    ![-1, -3, -7, 1], ![-1, 1, -7, 1], ![0, -2, -8, 1], ![0, -2, 8, 1], ![-1, 5, -7, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative202_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative202Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative202_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative202Code
        oneOneTwoUpgradeRepresentative202Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 202. -/
def oneOneTwoUpgradeRepresentative202 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative202Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative202_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative202Witnesses
  checked := oneOneTwoUpgradeRepresentative202_checked

/-- Escalation code for representative 203. -/
def oneOneTwoUpgradeRepresentative203Code : OneOneTwoUpgradeCode :=
  (10, 13, 12)

/-- Finite witness vectors for representative 203. -/
def oneOneTwoUpgradeRepresentative203Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative203_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative203Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative203_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative203Code
        oneOneTwoUpgradeRepresentative203Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 203. -/
def oneOneTwoUpgradeRepresentative203 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative203Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative203_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative203Witnesses
  checked := oneOneTwoUpgradeRepresentative203_checked

/-- Escalation code for representative 204. -/
def oneOneTwoUpgradeRepresentative204Code : OneOneTwoUpgradeCode :=
  (10, 13, 13)

/-- Finite witness vectors for representative 204. -/
def oneOneTwoUpgradeRepresentative204Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![-1, 0, -2, 1], ![-1, -3, 3, 1], ![-1, 1, 3, 1], ![1, 0, 4, 1], ![0, 5, -3, 1],
    ![-1, -2, 6, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative204_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative204Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative204_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative204Code
        oneOneTwoUpgradeRepresentative204Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 204. -/
def oneOneTwoUpgradeRepresentative204 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative204Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative204_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative204Witnesses
  checked := oneOneTwoUpgradeRepresentative204_checked

/-- Escalation code for representative 205. -/
def oneOneTwoUpgradeRepresentative205Code : OneOneTwoUpgradeCode :=
  (10, 13, 14)

/-- Finite witness vectors for representative 205. -/
def oneOneTwoUpgradeRepresentative205Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative205_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative205Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative205_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative205Code
        oneOneTwoUpgradeRepresentative205Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 205. -/
def oneOneTwoUpgradeRepresentative205 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative205Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative205_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative205Witnesses
  checked := oneOneTwoUpgradeRepresentative205_checked

/-- Escalation code for representative 206. -/
def oneOneTwoUpgradeRepresentative206Code : OneOneTwoUpgradeCode :=
  (11, 11, 10)

/-- Finite witness vectors for representative 206. -/
def oneOneTwoUpgradeRepresentative206Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, -2, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative206_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative206Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative206_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative206Code
        oneOneTwoUpgradeRepresentative206Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 206. -/
def oneOneTwoUpgradeRepresentative206 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative206Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative206_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative206Witnesses
  checked := oneOneTwoUpgradeRepresentative206_checked

/-- Escalation code for representative 207. -/
def oneOneTwoUpgradeRepresentative207Code : OneOneTwoUpgradeCode :=
  (11, 11, 11)

/-- Finite witness vectors for representative 207. -/
def oneOneTwoUpgradeRepresentative207Witnesses : Fin 24 → (Fin 4 → ℤ) :=
  ![![-1, -1, -2, 1], ![-2, 1, -3, 1], ![-2, 0, 4, 1], ![-2, -1, 5, 1], ![-2, 4, 4, 1],
    ![-1, 1, 6, 1], ![-2, 5, 5, 1], ![-2, -2, -8, 1], ![-2, -2, 8, 1], ![-2, 2, 8, 1],
    ![1, 7, 6, 1], ![-2, 6, -8, 1], ![-2, 6, 8, 1], ![-1, 3, -10, 1], ![-2, -1, -11, 1],
    ![-1, 2, -11, 1], ![-2, 10, -8, 1], ![-2, 0, -12, 1], ![-1, 6, -11, 1],
    ![-2, 4, -12, 1], ![-1, 16, 1, 1], ![-2, 15, 5, 1], ![-2, 1, 13, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative207_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative207Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative207_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative207Code
        oneOneTwoUpgradeRepresentative207Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 207. -/
def oneOneTwoUpgradeRepresentative207 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative207Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative207_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative207Witnesses
  checked := oneOneTwoUpgradeRepresentative207_checked

/-- Escalation code for representative 208. -/
def oneOneTwoUpgradeRepresentative208Code : OneOneTwoUpgradeCode :=
  (11, 11, 12)

/-- Finite witness vectors for representative 208. -/
def oneOneTwoUpgradeRepresentative208Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![-2, 0, -2, 1], ![-2, -2, -4, 1], ![-2, -2, 4, 1], ![-2, 2, 4, 1], ![0, 6, -2, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative208_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative208Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative208_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative208Code
        oneOneTwoUpgradeRepresentative208Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 208. -/
def oneOneTwoUpgradeRepresentative208 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative208Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative208_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative208Witnesses
  checked := oneOneTwoUpgradeRepresentative208_checked

/-- Escalation code for representative 209. -/
def oneOneTwoUpgradeRepresentative209Code : OneOneTwoUpgradeCode :=
  (11, 11, 13)

/-- Finite witness vectors for representative 209. -/
def oneOneTwoUpgradeRepresentative209Witnesses : Fin 20 → (Fin 4 → ℤ) :=
  ![![-2, 1, -1, 1], ![-2, 0, -4, 1], ![-1, 0, -5, 1], ![-2, 4, -4, 1], ![-1, 4, -5, 1],
    ![0, 5, -5, 1], ![-2, -2, -8, 1], ![-2, -1, 7, 1], ![-2, -1, -9, 1], ![-2, -2, 8, 1],
    ![-2, 2, 8, 1], ![-2, 5, -9, 1], ![-2, 7, 7, 1], ![-2, 6, 8, 1], ![-1, -1, 10, 1],
    ![-2, 10, -8, 1], ![-1, 10, 7, 1], ![-1, 0, 11, 1], ![-2, 10, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative209_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative209Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative209_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative209Code
        oneOneTwoUpgradeRepresentative209Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 209. -/
def oneOneTwoUpgradeRepresentative209 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative209Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative209_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative209Witnesses
  checked := oneOneTwoUpgradeRepresentative209_checked

/-- Escalation code for representative 210. -/
def oneOneTwoUpgradeRepresentative210Code : OneOneTwoUpgradeCode :=
  (11, 11, 14)

/-- Finite witness vectors for representative 210. -/
def oneOneTwoUpgradeRepresentative210Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-1, -1, 1, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative210_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative210Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative210_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative210Code
        oneOneTwoUpgradeRepresentative210Witnesses =
      true :=
  by decide +kernel

end Freely290
