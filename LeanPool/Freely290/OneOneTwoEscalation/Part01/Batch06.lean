/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch01
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch02
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch03
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch04
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch05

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

/-- The checked finite certificate for representative 210. -/
def oneOneTwoUpgradeRepresentative210 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative210Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative210_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative210Witnesses
  checked := oneOneTwoUpgradeRepresentative210_checked

/-- Escalation code for representative 211. -/
def oneOneTwoUpgradeRepresentative211Code : OneOneTwoUpgradeCode :=
  (11, 11, 15)

/-- Finite witness vectors for representative 211. -/
def oneOneTwoUpgradeRepresentative211Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![-2, -1, 1, 1], ![-1, 2, 1, 1], ![-1, 4, -3, 1], ![-2, 0, 4, 1], ![-2, 1, -7, 1],
    ![-2, -2, -8, 1], ![-2, 2, -8, 1], ![-1, 9, -2, 1], ![1, 3, 6, 1], ![-2, 6, -8, 1],
    ![-2, -2, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative211_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative211Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative211_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative211Code
        oneOneTwoUpgradeRepresentative211Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 211. -/
def oneOneTwoUpgradeRepresentative211 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative211Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative211_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative211Witnesses
  checked := oneOneTwoUpgradeRepresentative211_checked

/-- Escalation code for representative 212. -/
def oneOneTwoUpgradeRepresentative212Code : OneOneTwoUpgradeCode :=
  (11, 11, 16)

/-- Finite witness vectors for representative 212. -/
def oneOneTwoUpgradeRepresentative212Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, -2, 1, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative212_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative212Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative212_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative212Code
        oneOneTwoUpgradeRepresentative212Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 212. -/
def oneOneTwoUpgradeRepresentative212 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative212Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative212_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative212Witnesses
  checked := oneOneTwoUpgradeRepresentative212_checked

/-- Escalation code for representative 213. -/
def oneOneTwoUpgradeRepresentative213Code : OneOneTwoUpgradeCode :=
  (11, 12, 10)

/-- Finite witness vectors for representative 213. -/
def oneOneTwoUpgradeRepresentative213Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![-2, -1, 2, 1], ![0, 2, 1, 1], ![-2, 4, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative213_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative213Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative213_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative213Code
        oneOneTwoUpgradeRepresentative213Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 213. -/
def oneOneTwoUpgradeRepresentative213 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative213Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative213_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative213Witnesses
  checked := oneOneTwoUpgradeRepresentative213_checked

/-- Escalation code for representative 214. -/
def oneOneTwoUpgradeRepresentative214Code : OneOneTwoUpgradeCode :=
  (11, 12, 11)

/-- Finite witness vectors for representative 214. -/
def oneOneTwoUpgradeRepresentative214Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![-2, -2, 2, 1], ![-2, 2, -2, 1], ![-2, 0, 4, 1], ![-2, 3, -4, 1], ![-1, 6, -1, 1],
    ![-2, 1, 6, 1], ![-1, -2, 7, 1], ![-2, -1, -8, 1], ![-2, -1, 8, 1], ![-1, -2, -9, 1],
    ![0, 3, 8, 1], ![-1, 11, 1, 1], ![-2, 1, -10, 1], ![-2, 11, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative214_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative214Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative214_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative214Code
        oneOneTwoUpgradeRepresentative214Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 214. -/
def oneOneTwoUpgradeRepresentative214 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative214Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative214_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative214Witnesses
  checked := oneOneTwoUpgradeRepresentative214_checked

/-- Escalation code for representative 215. -/
def oneOneTwoUpgradeRepresentative215Code : OneOneTwoUpgradeCode :=
  (11, 12, 12)

/-- Finite witness vectors for representative 215. -/
def oneOneTwoUpgradeRepresentative215Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![-2, 0, -2, 1], ![-2, -1, -4, 1], ![-2, -1, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative215_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative215Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative215_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative215Code
        oneOneTwoUpgradeRepresentative215Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 215. -/
def oneOneTwoUpgradeRepresentative215 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative215Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative215_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative215Witnesses
  checked := oneOneTwoUpgradeRepresentative215_checked

/-- Escalation code for representative 216. -/
def oneOneTwoUpgradeRepresentative216Code : OneOneTwoUpgradeCode :=
  (11, 12, 13)

/-- Finite witness vectors for representative 216. -/
def oneOneTwoUpgradeRepresentative216Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![-1, -2, -3, 1], ![-2, 0, -4, 1], ![-2, 4, 0, 1], ![-2, 5, -2, 1], ![-2, 2, -6, 1],
    ![-2, -2, 6, 1], ![-2, -1, -8, 1], ![-1, -1, 7, 1], ![-1, -1, -9, 1], ![-2, -1, 8, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative216_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative216Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative216_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative216Code
        oneOneTwoUpgradeRepresentative216Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 216. -/
def oneOneTwoUpgradeRepresentative216 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative216Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative216_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative216Witnesses
  checked := oneOneTwoUpgradeRepresentative216_checked

/-- Escalation code for representative 217. -/
def oneOneTwoUpgradeRepresentative217Code : OneOneTwoUpgradeCode :=
  (11, 12, 14)

/-- Finite witness vectors for representative 217. -/
def oneOneTwoUpgradeRepresentative217Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, 1, -1, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative217_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative217Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative217_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative217Code
        oneOneTwoUpgradeRepresentative217Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 217. -/
def oneOneTwoUpgradeRepresentative217 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative217Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative217_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative217Witnesses
  checked := oneOneTwoUpgradeRepresentative217_checked

/-- Escalation code for representative 218. -/
def oneOneTwoUpgradeRepresentative218Code : OneOneTwoUpgradeCode :=
  (11, 12, 15)

/-- Finite witness vectors for representative 218. -/
def oneOneTwoUpgradeRepresentative218Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![-2, 1, -2, 1], ![-1, -2, -5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative218_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative218Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative218_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative218Code
        oneOneTwoUpgradeRepresentative218Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 218. -/
def oneOneTwoUpgradeRepresentative218 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative218Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative218_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative218Witnesses
  checked := oneOneTwoUpgradeRepresentative218_checked

/-- Escalation code for representative 219. -/
def oneOneTwoUpgradeRepresentative219Code : OneOneTwoUpgradeCode :=
  (11, 13, 10)

/-- Finite witness vectors for representative 219. -/
def oneOneTwoUpgradeRepresentative219Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative219_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative219Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative219_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative219Code
        oneOneTwoUpgradeRepresentative219Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 219. -/
def oneOneTwoUpgradeRepresentative219 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative219Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative219_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative219Witnesses
  checked := oneOneTwoUpgradeRepresentative219_checked

/-- Escalation code for representative 220. -/
def oneOneTwoUpgradeRepresentative220Code : OneOneTwoUpgradeCode :=
  (11, 13, 11)

/-- Finite witness vectors for representative 220. -/
def oneOneTwoUpgradeRepresentative220Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![-1, 0, 1, 1], ![-2, -2, -4, 1], ![-2, -3, -5, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative220_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative220Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative220_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative220Code
        oneOneTwoUpgradeRepresentative220Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 220. -/
def oneOneTwoUpgradeRepresentative220 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative220Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative220_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative220Witnesses
  checked := oneOneTwoUpgradeRepresentative220_checked

/-- Escalation code for representative 221. -/
def oneOneTwoUpgradeRepresentative221Code : OneOneTwoUpgradeCode :=
  (11, 13, 12)

/-- Finite witness vectors for representative 221. -/
def oneOneTwoUpgradeRepresentative221Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative221_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative221Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative221_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative221Code
        oneOneTwoUpgradeRepresentative221Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 221. -/
def oneOneTwoUpgradeRepresentative221 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative221Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative221_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative221Witnesses
  checked := oneOneTwoUpgradeRepresentative221_checked

/-- Escalation code for representative 222. -/
def oneOneTwoUpgradeRepresentative222Code : OneOneTwoUpgradeCode :=
  (12, 12, 10)

/-- Finite witness vectors for representative 222. -/
def oneOneTwoUpgradeRepresentative222Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, 1, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative222_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative222Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative222_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative222Code
        oneOneTwoUpgradeRepresentative222Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 222. -/
def oneOneTwoUpgradeRepresentative222 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative222Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative222_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative222Witnesses
  checked := oneOneTwoUpgradeRepresentative222_checked

/-- Escalation code for representative 223. -/
def oneOneTwoUpgradeRepresentative223Code : OneOneTwoUpgradeCode :=
  (12, 12, 11)

/-- Finite witness vectors for representative 223. -/
def oneOneTwoUpgradeRepresentative223Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![-2, -1, 2, 1], ![-2, -2, -4, 1], ![-1, 0, 4, 1], ![-1, 3, -4, 1], ![0, 4, -4, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative223_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative223Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative223_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative223Code
        oneOneTwoUpgradeRepresentative223Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 223. -/
def oneOneTwoUpgradeRepresentative223 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative223Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative223_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative223Witnesses
  checked := oneOneTwoUpgradeRepresentative223_checked

/-- Escalation code for representative 224. -/
def oneOneTwoUpgradeRepresentative224Code : OneOneTwoUpgradeCode :=
  (12, 12, 12)

/-- Finite witness vectors for representative 224. -/
def oneOneTwoUpgradeRepresentative224Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, -2, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative224_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative224Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative224_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative224Code
        oneOneTwoUpgradeRepresentative224Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 224. -/
def oneOneTwoUpgradeRepresentative224 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative224Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative224_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative224Witnesses
  checked := oneOneTwoUpgradeRepresentative224_checked

/-- Escalation code for representative 225. -/
def oneOneTwoUpgradeRepresentative225Code : OneOneTwoUpgradeCode :=
  (12, 12, 13)

/-- Finite witness vectors for representative 225. -/
def oneOneTwoUpgradeRepresentative225Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, 1, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative225_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative225Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative225_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative225Code
        oneOneTwoUpgradeRepresentative225Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 225. -/
def oneOneTwoUpgradeRepresentative225 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative225Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative225_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative225Witnesses
  checked := oneOneTwoUpgradeRepresentative225_checked

/-- Look up the coefficient code by its representative index. -/
def oneOneTwoUpgradeRepresentativeCodes : Fin 226 → OneOneTwoUpgradeCode :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (![oneOneTwoUpgradeRepresentative000Code, oneOneTwoUpgradeRepresentative001Code,
            oneOneTwoUpgradeRepresentative002Code, oneOneTwoUpgradeRepresentative003Code,
            oneOneTwoUpgradeRepresentative004Code, oneOneTwoUpgradeRepresentative005Code,
            oneOneTwoUpgradeRepresentative006Code, oneOneTwoUpgradeRepresentative007Code,
            oneOneTwoUpgradeRepresentative008Code, oneOneTwoUpgradeRepresentative009Code,
            oneOneTwoUpgradeRepresentative010Code, oneOneTwoUpgradeRepresentative011Code,
            oneOneTwoUpgradeRepresentative012Code, oneOneTwoUpgradeRepresentative013Code])
          (![oneOneTwoUpgradeRepresentative014Code, oneOneTwoUpgradeRepresentative015Code,
            oneOneTwoUpgradeRepresentative016Code, oneOneTwoUpgradeRepresentative017Code,
            oneOneTwoUpgradeRepresentative018Code, oneOneTwoUpgradeRepresentative019Code,
            oneOneTwoUpgradeRepresentative020Code, oneOneTwoUpgradeRepresentative021Code,
            oneOneTwoUpgradeRepresentative022Code, oneOneTwoUpgradeRepresentative023Code,
            oneOneTwoUpgradeRepresentative024Code, oneOneTwoUpgradeRepresentative025Code,
            oneOneTwoUpgradeRepresentative026Code, oneOneTwoUpgradeRepresentative027Code]))
        (Fin.append
          (![oneOneTwoUpgradeRepresentative028Code, oneOneTwoUpgradeRepresentative029Code,
            oneOneTwoUpgradeRepresentative030Code, oneOneTwoUpgradeRepresentative031Code,
            oneOneTwoUpgradeRepresentative032Code, oneOneTwoUpgradeRepresentative033Code,
            oneOneTwoUpgradeRepresentative034Code, oneOneTwoUpgradeRepresentative035Code,
            oneOneTwoUpgradeRepresentative036Code, oneOneTwoUpgradeRepresentative037Code,
            oneOneTwoUpgradeRepresentative038Code, oneOneTwoUpgradeRepresentative039Code,
            oneOneTwoUpgradeRepresentative040Code, oneOneTwoUpgradeRepresentative041Code])
          (![oneOneTwoUpgradeRepresentative042Code, oneOneTwoUpgradeRepresentative043Code,
            oneOneTwoUpgradeRepresentative044Code, oneOneTwoUpgradeRepresentative045Code,
            oneOneTwoUpgradeRepresentative046Code, oneOneTwoUpgradeRepresentative047Code,
            oneOneTwoUpgradeRepresentative048Code, oneOneTwoUpgradeRepresentative049Code,
            oneOneTwoUpgradeRepresentative050Code, oneOneTwoUpgradeRepresentative051Code,
            oneOneTwoUpgradeRepresentative052Code, oneOneTwoUpgradeRepresentative053Code,
            oneOneTwoUpgradeRepresentative054Code, oneOneTwoUpgradeRepresentative055Code])))
      (Fin.append
        (Fin.append
          (![oneOneTwoUpgradeRepresentative056Code, oneOneTwoUpgradeRepresentative057Code,
            oneOneTwoUpgradeRepresentative058Code, oneOneTwoUpgradeRepresentative059Code,
            oneOneTwoUpgradeRepresentative060Code, oneOneTwoUpgradeRepresentative061Code,
            oneOneTwoUpgradeRepresentative062Code, oneOneTwoUpgradeRepresentative063Code,
            oneOneTwoUpgradeRepresentative064Code, oneOneTwoUpgradeRepresentative065Code,
            oneOneTwoUpgradeRepresentative066Code, oneOneTwoUpgradeRepresentative067Code,
            oneOneTwoUpgradeRepresentative068Code, oneOneTwoUpgradeRepresentative069Code])
          (![oneOneTwoUpgradeRepresentative070Code, oneOneTwoUpgradeRepresentative071Code,
            oneOneTwoUpgradeRepresentative072Code, oneOneTwoUpgradeRepresentative073Code,
            oneOneTwoUpgradeRepresentative074Code, oneOneTwoUpgradeRepresentative075Code,
            oneOneTwoUpgradeRepresentative076Code, oneOneTwoUpgradeRepresentative077Code,
            oneOneTwoUpgradeRepresentative078Code, oneOneTwoUpgradeRepresentative079Code,
            oneOneTwoUpgradeRepresentative080Code, oneOneTwoUpgradeRepresentative081Code,
            oneOneTwoUpgradeRepresentative082Code, oneOneTwoUpgradeRepresentative083Code]))
        (Fin.append
          (![oneOneTwoUpgradeRepresentative084Code, oneOneTwoUpgradeRepresentative085Code,
            oneOneTwoUpgradeRepresentative086Code, oneOneTwoUpgradeRepresentative087Code,
            oneOneTwoUpgradeRepresentative088Code, oneOneTwoUpgradeRepresentative089Code,
            oneOneTwoUpgradeRepresentative090Code, oneOneTwoUpgradeRepresentative091Code,
            oneOneTwoUpgradeRepresentative092Code, oneOneTwoUpgradeRepresentative093Code,
            oneOneTwoUpgradeRepresentative094Code, oneOneTwoUpgradeRepresentative095Code,
            oneOneTwoUpgradeRepresentative096Code, oneOneTwoUpgradeRepresentative097Code])
          (![oneOneTwoUpgradeRepresentative098Code, oneOneTwoUpgradeRepresentative099Code,
            oneOneTwoUpgradeRepresentative100Code, oneOneTwoUpgradeRepresentative101Code,
            oneOneTwoUpgradeRepresentative102Code, oneOneTwoUpgradeRepresentative103Code,
            oneOneTwoUpgradeRepresentative104Code, oneOneTwoUpgradeRepresentative105Code,
            oneOneTwoUpgradeRepresentative106Code, oneOneTwoUpgradeRepresentative107Code,
            oneOneTwoUpgradeRepresentative108Code, oneOneTwoUpgradeRepresentative109Code,
            oneOneTwoUpgradeRepresentative110Code, oneOneTwoUpgradeRepresentative111Code,
            oneOneTwoUpgradeRepresentative112Code]))))
    (Fin.append
      (Fin.append
        (Fin.append
          (![oneOneTwoUpgradeRepresentative113Code, oneOneTwoUpgradeRepresentative114Code,
            oneOneTwoUpgradeRepresentative115Code, oneOneTwoUpgradeRepresentative116Code,
            oneOneTwoUpgradeRepresentative117Code, oneOneTwoUpgradeRepresentative118Code,
            oneOneTwoUpgradeRepresentative119Code, oneOneTwoUpgradeRepresentative120Code,
            oneOneTwoUpgradeRepresentative121Code, oneOneTwoUpgradeRepresentative122Code,
            oneOneTwoUpgradeRepresentative123Code, oneOneTwoUpgradeRepresentative124Code,
            oneOneTwoUpgradeRepresentative125Code, oneOneTwoUpgradeRepresentative126Code])
          (![oneOneTwoUpgradeRepresentative127Code, oneOneTwoUpgradeRepresentative128Code,
            oneOneTwoUpgradeRepresentative129Code, oneOneTwoUpgradeRepresentative130Code,
            oneOneTwoUpgradeRepresentative131Code, oneOneTwoUpgradeRepresentative132Code,
            oneOneTwoUpgradeRepresentative133Code, oneOneTwoUpgradeRepresentative134Code,
            oneOneTwoUpgradeRepresentative135Code, oneOneTwoUpgradeRepresentative136Code,
            oneOneTwoUpgradeRepresentative137Code, oneOneTwoUpgradeRepresentative138Code,
            oneOneTwoUpgradeRepresentative139Code, oneOneTwoUpgradeRepresentative140Code]))
        (Fin.append
          (![oneOneTwoUpgradeRepresentative141Code, oneOneTwoUpgradeRepresentative142Code,
            oneOneTwoUpgradeRepresentative143Code, oneOneTwoUpgradeRepresentative144Code,
            oneOneTwoUpgradeRepresentative145Code, oneOneTwoUpgradeRepresentative146Code,
            oneOneTwoUpgradeRepresentative147Code, oneOneTwoUpgradeRepresentative148Code,
            oneOneTwoUpgradeRepresentative149Code, oneOneTwoUpgradeRepresentative150Code,
            oneOneTwoUpgradeRepresentative151Code, oneOneTwoUpgradeRepresentative152Code,
            oneOneTwoUpgradeRepresentative153Code, oneOneTwoUpgradeRepresentative154Code])
          (![oneOneTwoUpgradeRepresentative155Code, oneOneTwoUpgradeRepresentative156Code,
            oneOneTwoUpgradeRepresentative157Code, oneOneTwoUpgradeRepresentative158Code,
            oneOneTwoUpgradeRepresentative159Code, oneOneTwoUpgradeRepresentative160Code,
            oneOneTwoUpgradeRepresentative161Code, oneOneTwoUpgradeRepresentative162Code,
            oneOneTwoUpgradeRepresentative163Code, oneOneTwoUpgradeRepresentative164Code,
            oneOneTwoUpgradeRepresentative165Code, oneOneTwoUpgradeRepresentative166Code,
            oneOneTwoUpgradeRepresentative167Code, oneOneTwoUpgradeRepresentative168Code])))
      (Fin.append
        (Fin.append
          (![oneOneTwoUpgradeRepresentative169Code, oneOneTwoUpgradeRepresentative170Code,
            oneOneTwoUpgradeRepresentative171Code, oneOneTwoUpgradeRepresentative172Code,
            oneOneTwoUpgradeRepresentative173Code, oneOneTwoUpgradeRepresentative174Code,
            oneOneTwoUpgradeRepresentative175Code, oneOneTwoUpgradeRepresentative176Code,
            oneOneTwoUpgradeRepresentative177Code, oneOneTwoUpgradeRepresentative178Code,
            oneOneTwoUpgradeRepresentative179Code, oneOneTwoUpgradeRepresentative180Code,
            oneOneTwoUpgradeRepresentative181Code, oneOneTwoUpgradeRepresentative182Code])
          (![oneOneTwoUpgradeRepresentative183Code, oneOneTwoUpgradeRepresentative184Code,
            oneOneTwoUpgradeRepresentative185Code, oneOneTwoUpgradeRepresentative186Code,
            oneOneTwoUpgradeRepresentative187Code, oneOneTwoUpgradeRepresentative188Code,
            oneOneTwoUpgradeRepresentative189Code, oneOneTwoUpgradeRepresentative190Code,
            oneOneTwoUpgradeRepresentative191Code, oneOneTwoUpgradeRepresentative192Code,
            oneOneTwoUpgradeRepresentative193Code, oneOneTwoUpgradeRepresentative194Code,
            oneOneTwoUpgradeRepresentative195Code, oneOneTwoUpgradeRepresentative196Code]))
        (Fin.append
          (![oneOneTwoUpgradeRepresentative197Code, oneOneTwoUpgradeRepresentative198Code,
            oneOneTwoUpgradeRepresentative199Code, oneOneTwoUpgradeRepresentative200Code,
            oneOneTwoUpgradeRepresentative201Code, oneOneTwoUpgradeRepresentative202Code,
            oneOneTwoUpgradeRepresentative203Code, oneOneTwoUpgradeRepresentative204Code,
            oneOneTwoUpgradeRepresentative205Code, oneOneTwoUpgradeRepresentative206Code,
            oneOneTwoUpgradeRepresentative207Code, oneOneTwoUpgradeRepresentative208Code,
            oneOneTwoUpgradeRepresentative209Code, oneOneTwoUpgradeRepresentative210Code])
          (![oneOneTwoUpgradeRepresentative211Code, oneOneTwoUpgradeRepresentative212Code,
            oneOneTwoUpgradeRepresentative213Code, oneOneTwoUpgradeRepresentative214Code,
            oneOneTwoUpgradeRepresentative215Code, oneOneTwoUpgradeRepresentative216Code,
            oneOneTwoUpgradeRepresentative217Code, oneOneTwoUpgradeRepresentative218Code,
            oneOneTwoUpgradeRepresentative219Code, oneOneTwoUpgradeRepresentative220Code,
            oneOneTwoUpgradeRepresentative221Code, oneOneTwoUpgradeRepresentative222Code,
            oneOneTwoUpgradeRepresentative223Code, oneOneTwoUpgradeRepresentative224Code,
            oneOneTwoUpgradeRepresentative225Code]))))

private theorem oneOneTwoUpgradeRepresentativeCasesLeft (i : Fin 113) :
    Universal (oneOneTwoUpgradeForm (oneOneTwoUpgradeRepresentativeCodes (Fin.castAdd 113 i))) := by
  fin_cases i
  · exact oneOneTwoUpgradeRepresentative000.universal
  · exact oneOneTwoUpgradeRepresentative001.universal
  · exact oneOneTwoUpgradeRepresentative002.universal
  · exact oneOneTwoUpgradeRepresentative003.universal
  · exact oneOneTwoUpgradeRepresentative004.universal
  · exact oneOneTwoUpgradeRepresentative005.universal
  · exact oneOneTwoUpgradeRepresentative006.universal
  · exact oneOneTwoUpgradeRepresentative007.universal
  · exact oneOneTwoUpgradeRepresentative008.universal
  · exact oneOneTwoUpgradeRepresentative009.universal
  · exact oneOneTwoUpgradeRepresentative010.universal
  · exact oneOneTwoUpgradeRepresentative011.universal
  · exact oneOneTwoUpgradeRepresentative012.universal
  · exact oneOneTwoUpgradeRepresentative013.universal
  · exact oneOneTwoUpgradeRepresentative014.universal
  · exact oneOneTwoUpgradeRepresentative015.universal
  · exact oneOneTwoUpgradeRepresentative016.universal
  · exact oneOneTwoUpgradeRepresentative017.universal
  · exact oneOneTwoUpgradeRepresentative018.universal
  · exact oneOneTwoUpgradeRepresentative019.universal
  · exact oneOneTwoUpgradeRepresentative020.universal
  · exact oneOneTwoUpgradeRepresentative021.universal
  · exact oneOneTwoUpgradeRepresentative022.universal
  · exact oneOneTwoUpgradeRepresentative023.universal
  · exact oneOneTwoUpgradeRepresentative024.universal
  · exact oneOneTwoUpgradeRepresentative025.universal
  · exact oneOneTwoUpgradeRepresentative026.universal
  · exact oneOneTwoUpgradeRepresentative027.universal
  · exact oneOneTwoUpgradeRepresentative028.universal
  · exact oneOneTwoUpgradeRepresentative029.universal
  · exact oneOneTwoUpgradeRepresentative030.universal
  · exact oneOneTwoUpgradeRepresentative031.universal
  · exact oneOneTwoUpgradeRepresentative032.universal
  · exact oneOneTwoUpgradeRepresentative033.universal
  · exact oneOneTwoUpgradeRepresentative034.universal
  · exact oneOneTwoUpgradeRepresentative035.universal
  · exact oneOneTwoUpgradeRepresentative036.universal
  · exact oneOneTwoUpgradeRepresentative037.universal
  · exact oneOneTwoUpgradeRepresentative038.universal
  · exact oneOneTwoUpgradeRepresentative039.universal
  · exact oneOneTwoUpgradeRepresentative040.universal
  · exact oneOneTwoUpgradeRepresentative041.universal
  · exact oneOneTwoUpgradeRepresentative042.universal
  · exact oneOneTwoUpgradeRepresentative043.universal
  · exact oneOneTwoUpgradeRepresentative044.universal
  · exact oneOneTwoUpgradeRepresentative045.universal
  · exact oneOneTwoUpgradeRepresentative046.universal
  · exact oneOneTwoUpgradeRepresentative047.universal
  · exact oneOneTwoUpgradeRepresentative048.universal
  · exact oneOneTwoUpgradeRepresentative049.universal
  · exact oneOneTwoUpgradeRepresentative050.universal
  · exact oneOneTwoUpgradeRepresentative051.universal
  · exact oneOneTwoUpgradeRepresentative052.universal
  · exact oneOneTwoUpgradeRepresentative053.universal
  · exact oneOneTwoUpgradeRepresentative054.universal
  · exact oneOneTwoUpgradeRepresentative055.universal
  · exact oneOneTwoUpgradeRepresentative056.universal
  · exact oneOneTwoUpgradeRepresentative057.universal
  · exact oneOneTwoUpgradeRepresentative058.universal
  · exact oneOneTwoUpgradeRepresentative059.universal
  · exact oneOneTwoUpgradeRepresentative060.universal
  · exact oneOneTwoUpgradeRepresentative061.universal
  · exact oneOneTwoUpgradeRepresentative062.universal
  · exact oneOneTwoUpgradeRepresentative063.universal
  · exact oneOneTwoUpgradeRepresentative064.universal
  · exact oneOneTwoUpgradeRepresentative065.universal
  · exact oneOneTwoUpgradeRepresentative066.universal
  · exact oneOneTwoUpgradeRepresentative067.universal
  · exact oneOneTwoUpgradeRepresentative068.universal
  · exact oneOneTwoUpgradeRepresentative069.universal
  · exact oneOneTwoUpgradeRepresentative070.universal
  · exact oneOneTwoUpgradeRepresentative071.universal
  · exact oneOneTwoUpgradeRepresentative072.universal
  · exact oneOneTwoUpgradeRepresentative073.universal
  · exact oneOneTwoUpgradeRepresentative074.universal
  · exact oneOneTwoUpgradeRepresentative075.universal
  · exact oneOneTwoUpgradeRepresentative076.universal
  · exact oneOneTwoUpgradeRepresentative077.universal
  · exact oneOneTwoUpgradeRepresentative078.universal
  · exact oneOneTwoUpgradeRepresentative079.universal
  · exact oneOneTwoUpgradeRepresentative080.universal
  · exact oneOneTwoUpgradeRepresentative081.universal
  · exact oneOneTwoUpgradeRepresentative082.universal
  · exact oneOneTwoUpgradeRepresentative083.universal
  · exact oneOneTwoUpgradeRepresentative084.universal
  · exact oneOneTwoUpgradeRepresentative085.universal
  · exact oneOneTwoUpgradeRepresentative086.universal
  · exact oneOneTwoUpgradeRepresentative087.universal
  · exact oneOneTwoUpgradeRepresentative088.universal
  · exact oneOneTwoUpgradeRepresentative089.universal
  · exact oneOneTwoUpgradeRepresentative090.universal
  · exact oneOneTwoUpgradeRepresentative091.universal
  · exact oneOneTwoUpgradeRepresentative092.universal
  · exact oneOneTwoUpgradeRepresentative093.universal
  · exact oneOneTwoUpgradeRepresentative094.universal
  · exact oneOneTwoUpgradeRepresentative095.universal
  · exact oneOneTwoUpgradeRepresentative096.universal
  · exact oneOneTwoUpgradeRepresentative097.universal
  · exact oneOneTwoUpgradeRepresentative098.universal
  · exact oneOneTwoUpgradeRepresentative099.universal
  · exact oneOneTwoUpgradeRepresentative100.universal
  · exact oneOneTwoUpgradeRepresentative101.universal
  · exact oneOneTwoUpgradeRepresentative102.universal
  · exact oneOneTwoUpgradeRepresentative103.universal
  · exact oneOneTwoUpgradeRepresentative104.universal
  · exact oneOneTwoUpgradeRepresentative105.universal
  · exact oneOneTwoUpgradeRepresentative106.universal
  · exact oneOneTwoUpgradeRepresentative107.universal
  · exact oneOneTwoUpgradeRepresentative108.universal
  · exact oneOneTwoUpgradeRepresentative109.universal
  · exact oneOneTwoUpgradeRepresentative110.universal
  · exact oneOneTwoUpgradeRepresentative111.universal
  · exact oneOneTwoUpgradeRepresentative112.universal

private theorem oneOneTwoUpgradeRepresentativeCasesRight (i : Fin 113) :
    Universal (oneOneTwoUpgradeForm (oneOneTwoUpgradeRepresentativeCodes (Fin.natAdd 113 i))) := by
  fin_cases i
  · exact oneOneTwoUpgradeRepresentative113.universal
  · exact oneOneTwoUpgradeRepresentative114.universal
  · exact oneOneTwoUpgradeRepresentative115.universal
  · exact oneOneTwoUpgradeRepresentative116.universal
  · exact oneOneTwoUpgradeRepresentative117.universal
  · exact oneOneTwoUpgradeRepresentative118.universal
  · exact oneOneTwoUpgradeRepresentative119.universal
  · exact oneOneTwoUpgradeRepresentative120.universal
  · exact oneOneTwoUpgradeRepresentative121.universal
  · exact oneOneTwoUpgradeRepresentative122.universal
  · exact oneOneTwoUpgradeRepresentative123.universal
  · exact oneOneTwoUpgradeRepresentative124.universal
  · exact oneOneTwoUpgradeRepresentative125.universal
  · exact oneOneTwoUpgradeRepresentative126.universal
  · exact oneOneTwoUpgradeRepresentative127.universal
  · exact oneOneTwoUpgradeRepresentative128.universal
  · exact oneOneTwoUpgradeRepresentative129.universal
  · exact oneOneTwoUpgradeRepresentative130.universal
  · exact oneOneTwoUpgradeRepresentative131.universal
  · exact oneOneTwoUpgradeRepresentative132.universal
  · exact oneOneTwoUpgradeRepresentative133.universal
  · exact oneOneTwoUpgradeRepresentative134.universal
  · exact oneOneTwoUpgradeRepresentative135.universal
  · exact oneOneTwoUpgradeRepresentative136.universal
  · exact oneOneTwoUpgradeRepresentative137.universal
  · exact oneOneTwoUpgradeRepresentative138.universal
  · exact oneOneTwoUpgradeRepresentative139.universal
  · exact oneOneTwoUpgradeRepresentative140.universal
  · exact oneOneTwoUpgradeRepresentative141.universal
  · exact oneOneTwoUpgradeRepresentative142.universal
  · exact oneOneTwoUpgradeRepresentative143.universal
  · exact oneOneTwoUpgradeRepresentative144.universal
  · exact oneOneTwoUpgradeRepresentative145.universal
  · exact oneOneTwoUpgradeRepresentative146.universal
  · exact oneOneTwoUpgradeRepresentative147.universal
  · exact oneOneTwoUpgradeRepresentative148.universal
  · exact oneOneTwoUpgradeRepresentative149.universal
  · exact oneOneTwoUpgradeRepresentative150.universal
  · exact oneOneTwoUpgradeRepresentative151.universal
  · exact oneOneTwoUpgradeRepresentative152.universal
  · exact oneOneTwoUpgradeRepresentative153.universal
  · exact oneOneTwoUpgradeRepresentative154.universal
  · exact oneOneTwoUpgradeRepresentative155.universal
  · exact oneOneTwoUpgradeRepresentative156.universal
  · exact oneOneTwoUpgradeRepresentative157.universal
  · exact oneOneTwoUpgradeRepresentative158.universal
  · exact oneOneTwoUpgradeRepresentative159.universal
  · exact oneOneTwoUpgradeRepresentative160.universal
  · exact oneOneTwoUpgradeRepresentative161.universal
  · exact oneOneTwoUpgradeRepresentative162.universal
  · exact oneOneTwoUpgradeRepresentative163.universal
  · exact oneOneTwoUpgradeRepresentative164.universal
  · exact oneOneTwoUpgradeRepresentative165.universal
  · exact oneOneTwoUpgradeRepresentative166.universal
  · exact oneOneTwoUpgradeRepresentative167.universal
  · exact oneOneTwoUpgradeRepresentative168.universal
  · exact oneOneTwoUpgradeRepresentative169.universal
  · exact oneOneTwoUpgradeRepresentative170.universal
  · exact oneOneTwoUpgradeRepresentative171.universal
  · exact oneOneTwoUpgradeRepresentative172.universal
  · exact oneOneTwoUpgradeRepresentative173.universal
  · exact oneOneTwoUpgradeRepresentative174.universal
  · exact oneOneTwoUpgradeRepresentative175.universal
  · exact oneOneTwoUpgradeRepresentative176.universal
  · exact oneOneTwoUpgradeRepresentative177.universal
  · exact oneOneTwoUpgradeRepresentative178.universal
  · exact oneOneTwoUpgradeRepresentative179.universal
  · exact oneOneTwoUpgradeRepresentative180.universal
  · exact oneOneTwoUpgradeRepresentative181.universal
  · exact oneOneTwoUpgradeRepresentative182.universal
  · exact oneOneTwoUpgradeRepresentative183.universal
  · exact oneOneTwoUpgradeRepresentative184.universal
  · exact oneOneTwoUpgradeRepresentative185.universal
  · exact oneOneTwoUpgradeRepresentative186.universal
  · exact oneOneTwoUpgradeRepresentative187.universal
  · exact oneOneTwoUpgradeRepresentative188.universal
  · exact oneOneTwoUpgradeRepresentative189.universal
  · exact oneOneTwoUpgradeRepresentative190.universal
  · exact oneOneTwoUpgradeRepresentative191.universal
  · exact oneOneTwoUpgradeRepresentative192.universal
  · exact oneOneTwoUpgradeRepresentative193.universal
  · exact oneOneTwoUpgradeRepresentative194.universal
  · exact oneOneTwoUpgradeRepresentative195.universal
  · exact oneOneTwoUpgradeRepresentative196.universal
  · exact oneOneTwoUpgradeRepresentative197.universal
  · exact oneOneTwoUpgradeRepresentative198.universal
  · exact oneOneTwoUpgradeRepresentative199.universal
  · exact oneOneTwoUpgradeRepresentative200.universal
  · exact oneOneTwoUpgradeRepresentative201.universal
  · exact oneOneTwoUpgradeRepresentative202.universal
  · exact oneOneTwoUpgradeRepresentative203.universal
  · exact oneOneTwoUpgradeRepresentative204.universal
  · exact oneOneTwoUpgradeRepresentative205.universal
  · exact oneOneTwoUpgradeRepresentative206.universal
  · exact oneOneTwoUpgradeRepresentative207.universal
  · exact oneOneTwoUpgradeRepresentative208.universal
  · exact oneOneTwoUpgradeRepresentative209.universal
  · exact oneOneTwoUpgradeRepresentative210.universal
  · exact oneOneTwoUpgradeRepresentative211.universal
  · exact oneOneTwoUpgradeRepresentative212.universal
  · exact oneOneTwoUpgradeRepresentative213.universal
  · exact oneOneTwoUpgradeRepresentative214.universal
  · exact oneOneTwoUpgradeRepresentative215.universal
  · exact oneOneTwoUpgradeRepresentative216.universal
  · exact oneOneTwoUpgradeRepresentative217.universal
  · exact oneOneTwoUpgradeRepresentative218.universal
  · exact oneOneTwoUpgradeRepresentative219.universal
  · exact oneOneTwoUpgradeRepresentative220.universal
  · exact oneOneTwoUpgradeRepresentative221.universal
  · exact oneOneTwoUpgradeRepresentative222.universal
  · exact oneOneTwoUpgradeRepresentative223.universal
  · exact oneOneTwoUpgradeRepresentative224.universal
  · exact oneOneTwoUpgradeRepresentative225.universal

theorem oneOneTwoUpgradeRepresentative_universal (i : Fin 226) :
    Universal (oneOneTwoUpgradeForm (oneOneTwoUpgradeRepresentativeCodes i)) := by
  refine Fin.addCases (m := 113) (n := 113) ?_ ?_ i
  · exact oneOneTwoUpgradeRepresentativeCasesLeft
  · exact oneOneTwoUpgradeRepresentativeCasesRight

/-- The one one two upgrade signed permutations data used in the quadratic-form certificates. -/
def oneOneTwoUpgradeSignedPermutations : Fin 16 → Matrix (Fin 4) (Fin 4) ℤ :=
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

/-- The one one two upgrade lookup 00 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At00 k).1))
            (oneOneTwoUpgradeMatrix (0, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At01 k).1))
            (oneOneTwoUpgradeMatrix (0, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At02 k).1))
            (oneOneTwoUpgradeMatrix (0, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At03 k).1))
            (oneOneTwoUpgradeMatrix (0, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At04 k).1))
            (oneOneTwoUpgradeMatrix (0, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (176, 15), (175, 15),
    (174, 14), (175, 14), (176, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup00At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At05 k).1))
            (oneOneTwoUpgradeMatrix (0, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 15), (129, 15),
    (128, 15), (127, 14), (128, 14), (129, 14), (130, 14), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup00At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At06 k).1))
            (oneOneTwoUpgradeMatrix (0, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (70, 13), (69, 13), (68, 13),
    (67, 12), (68, 12), (69, 12), (70, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup00At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At07 k).1))
            (oneOneTwoUpgradeMatrix (0, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 13), (129, 13),
    (128, 13), (127, 12), (128, 12), (129, 12), (130, 12), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup00At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At08 k).1))
            (oneOneTwoUpgradeMatrix (0, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (176, 13), (175, 13),
    (174, 12), (175, 12), (176, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup00At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At09 k).1))
            (oneOneTwoUpgradeMatrix (0, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At10 k).1))
            (oneOneTwoUpgradeMatrix (0, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At11 k).1))
            (oneOneTwoUpgradeMatrix (0, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At12 k).1))
            (oneOneTwoUpgradeMatrix (0, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At13 k).1))
            (oneOneTwoUpgradeMatrix (0, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 00 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup00At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup00At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup00At14 k).1))
            (oneOneTwoUpgradeMatrix (0, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup01At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At00 k).1))
            (oneOneTwoUpgradeMatrix (1, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup01At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At01 k).1))
            (oneOneTwoUpgradeMatrix (1, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup01At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At02 k).1))
            (oneOneTwoUpgradeMatrix (1, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (221, 15), (220, 15),
    (219, 14), (220, 14), (221, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup01At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At03 k).1))
            (oneOneTwoUpgradeMatrix (1, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 15), (204, 15), (203, 15),
    (202, 15), (201, 14), (202, 14), (203, 14), (204, 14), (205, 14), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup01At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At04 k).1))
            (oneOneTwoUpgradeMatrix (1, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 15), (172, 15), (171, 15), (170, 15),
    (169, 15), (168, 14), (169, 14), (170, 14), (171, 14), (172, 14), (173, 14), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup01At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At05 k).1))
            (oneOneTwoUpgradeMatrix (1, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (126, 15), (125, 15), (124, 15), (123, 15), (122, 15),
    (121, 15), (120, 14), (121, 14), (122, 14), (123, 14), (124, 14), (125, 14),
    (126, 14), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup01At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At06 k).1))
            (oneOneTwoUpgradeMatrix (1, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 13), (65, 13), (64, 13), (63, 13), (62, 13),
    (61, 13), (60, 12), (61, 12), (62, 12), (63, 12), (64, 12), (65, 12), (66, 12),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup01At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At07 k).1))
            (oneOneTwoUpgradeMatrix (1, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (126, 13), (125, 13), (124, 13), (123, 13), (122, 13),
    (121, 13), (120, 12), (121, 12), (122, 12), (123, 12), (124, 12), (125, 12),
    (126, 12), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup01At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At08 k).1))
            (oneOneTwoUpgradeMatrix (1, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 13), (172, 13), (171, 13), (170, 13),
    (169, 13), (168, 12), (169, 12), (170, 12), (171, 12), (172, 12), (173, 12), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup01At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At09 k).1))
            (oneOneTwoUpgradeMatrix (1, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 13), (204, 13), (203, 13),
    (202, 13), (201, 12), (202, 12), (203, 12), (204, 12), (205, 12), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

end Freely290
