/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoTwoEscalation.Batch01
public import LeanPool.Freely290.OneTwoTwoEscalation.Batch02
public import LeanPool.Freely290.OneTwoTwoEscalation.Batch03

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

/-- The checked finite certificate for representative 114. -/
def oneTwoTwoUpgradeRepresentative114 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative114Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative114_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative114Witnesses
  checked := oneTwoTwoUpgradeRepresentative114_checked

/-- Escalation code for representative 115. -/
def oneTwoTwoUpgradeRepresentative115Code : OneTwoTwoUpgradeCode :=
  (9, 10, 10)

/-- Finite witness vectors for representative 115. -/
def oneTwoTwoUpgradeRepresentative115Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![-2, -1, 1, 1], ![-1, -2, -3, 1], ![-2, 0, -4, 1], ![-2, 2, 2, 1], ![-2, -3, 3, 1],
    ![-2, 0, 4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative115_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative115Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative115_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative115Code
        oneTwoTwoUpgradeRepresentative115Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 115. -/
def oneTwoTwoUpgradeRepresentative115 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative115Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative115_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative115Witnesses
  checked := oneTwoTwoUpgradeRepresentative115_checked

/-- Escalation code for representative 116. -/
def oneTwoTwoUpgradeRepresentative116Code : OneTwoTwoUpgradeCode :=
  (10, 7, 7)

/-- Finite witness vectors for representative 116. -/
def oneTwoTwoUpgradeRepresentative116Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-1, 1, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative116_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative116Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative116_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative116Code
        oneTwoTwoUpgradeRepresentative116Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 116. -/
def oneTwoTwoUpgradeRepresentative116 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative116Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative116_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative116Witnesses
  checked := oneTwoTwoUpgradeRepresentative116_checked

/-- Escalation code for representative 117. -/
def oneTwoTwoUpgradeRepresentative117Code : OneTwoTwoUpgradeCode :=
  (10, 7, 8)

/-- Finite witness vectors for representative 117. -/
def oneTwoTwoUpgradeRepresentative117Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![-2, 0, -2, 1], ![-2, 2, -2, 1], ![1, 0, 2, 1], ![-2, 1, -4, 1], ![-2, 1, 4, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative117_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative117Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative117_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative117Code
        oneTwoTwoUpgradeRepresentative117Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 117. -/
def oneTwoTwoUpgradeRepresentative117 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative117Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative117_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative117Witnesses
  checked := oneTwoTwoUpgradeRepresentative117_checked

/-- Escalation code for representative 118. -/
def oneTwoTwoUpgradeRepresentative118Code : OneTwoTwoUpgradeCode :=
  (10, 7, 9)

/-- Finite witness vectors for representative 118. -/
def oneTwoTwoUpgradeRepresentative118Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative118_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative118Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative118_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative118Code
        oneTwoTwoUpgradeRepresentative118Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 118. -/
def oneTwoTwoUpgradeRepresentative118 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative118Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative118_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative118Witnesses
  checked := oneTwoTwoUpgradeRepresentative118_checked

/-- Escalation code for representative 119. -/
def oneTwoTwoUpgradeRepresentative119Code : OneTwoTwoUpgradeCode :=
  (10, 8, 8)

/-- Finite witness vectors for representative 119. -/
def oneTwoTwoUpgradeRepresentative119Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![-2, 0, -2, 1], ![-1, -2, -2, 1], ![-2, -1, 3, 1], ![-2, -3, -3, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative119_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative119Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative119_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative119Code
        oneTwoTwoUpgradeRepresentative119Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 119. -/
def oneTwoTwoUpgradeRepresentative119 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative119Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative119_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative119Witnesses
  checked := oneTwoTwoUpgradeRepresentative119_checked

/-- Escalation code for representative 120. -/
def oneTwoTwoUpgradeRepresentative120Code : OneTwoTwoUpgradeCode :=
  (10, 8, 9)

/-- Finite witness vectors for representative 120. -/
def oneTwoTwoUpgradeRepresentative120Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![-2, -2, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative120_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative120Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative120_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative120Code
        oneTwoTwoUpgradeRepresentative120Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 120. -/
def oneTwoTwoUpgradeRepresentative120 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative120Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative120_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative120Witnesses
  checked := oneTwoTwoUpgradeRepresentative120_checked

/-- Look up the coefficient code by its representative index. -/
def oneTwoTwoUpgradeRepresentativeCodes : Fin 121 → OneTwoTwoUpgradeCode :=
  Fin.append
    (Fin.append
      (Fin.append
        (![oneTwoTwoUpgradeRepresentative000Code, oneTwoTwoUpgradeRepresentative001Code,
          oneTwoTwoUpgradeRepresentative002Code, oneTwoTwoUpgradeRepresentative003Code,
          oneTwoTwoUpgradeRepresentative004Code, oneTwoTwoUpgradeRepresentative005Code,
          oneTwoTwoUpgradeRepresentative006Code, oneTwoTwoUpgradeRepresentative007Code,
          oneTwoTwoUpgradeRepresentative008Code, oneTwoTwoUpgradeRepresentative009Code,
          oneTwoTwoUpgradeRepresentative010Code, oneTwoTwoUpgradeRepresentative011Code,
          oneTwoTwoUpgradeRepresentative012Code, oneTwoTwoUpgradeRepresentative013Code,
          oneTwoTwoUpgradeRepresentative014Code])
        (![oneTwoTwoUpgradeRepresentative015Code, oneTwoTwoUpgradeRepresentative016Code,
          oneTwoTwoUpgradeRepresentative017Code, oneTwoTwoUpgradeRepresentative018Code,
          oneTwoTwoUpgradeRepresentative019Code, oneTwoTwoUpgradeRepresentative020Code,
          oneTwoTwoUpgradeRepresentative021Code, oneTwoTwoUpgradeRepresentative022Code,
          oneTwoTwoUpgradeRepresentative023Code, oneTwoTwoUpgradeRepresentative024Code,
          oneTwoTwoUpgradeRepresentative025Code, oneTwoTwoUpgradeRepresentative026Code,
          oneTwoTwoUpgradeRepresentative027Code, oneTwoTwoUpgradeRepresentative028Code,
          oneTwoTwoUpgradeRepresentative029Code]))
      (Fin.append
        (![oneTwoTwoUpgradeRepresentative030Code, oneTwoTwoUpgradeRepresentative031Code,
          oneTwoTwoUpgradeRepresentative032Code, oneTwoTwoUpgradeRepresentative033Code,
          oneTwoTwoUpgradeRepresentative034Code, oneTwoTwoUpgradeRepresentative035Code,
          oneTwoTwoUpgradeRepresentative036Code, oneTwoTwoUpgradeRepresentative037Code,
          oneTwoTwoUpgradeRepresentative038Code, oneTwoTwoUpgradeRepresentative039Code,
          oneTwoTwoUpgradeRepresentative040Code, oneTwoTwoUpgradeRepresentative041Code,
          oneTwoTwoUpgradeRepresentative042Code, oneTwoTwoUpgradeRepresentative043Code,
          oneTwoTwoUpgradeRepresentative044Code])
        (![oneTwoTwoUpgradeRepresentative045Code, oneTwoTwoUpgradeRepresentative046Code,
          oneTwoTwoUpgradeRepresentative047Code, oneTwoTwoUpgradeRepresentative048Code,
          oneTwoTwoUpgradeRepresentative049Code, oneTwoTwoUpgradeRepresentative050Code,
          oneTwoTwoUpgradeRepresentative051Code, oneTwoTwoUpgradeRepresentative052Code,
          oneTwoTwoUpgradeRepresentative053Code, oneTwoTwoUpgradeRepresentative054Code,
          oneTwoTwoUpgradeRepresentative055Code, oneTwoTwoUpgradeRepresentative056Code,
          oneTwoTwoUpgradeRepresentative057Code, oneTwoTwoUpgradeRepresentative058Code,
          oneTwoTwoUpgradeRepresentative059Code])))
    (Fin.append
      (Fin.append
        (![oneTwoTwoUpgradeRepresentative060Code, oneTwoTwoUpgradeRepresentative061Code,
          oneTwoTwoUpgradeRepresentative062Code, oneTwoTwoUpgradeRepresentative063Code,
          oneTwoTwoUpgradeRepresentative064Code, oneTwoTwoUpgradeRepresentative065Code,
          oneTwoTwoUpgradeRepresentative066Code, oneTwoTwoUpgradeRepresentative067Code,
          oneTwoTwoUpgradeRepresentative068Code, oneTwoTwoUpgradeRepresentative069Code,
          oneTwoTwoUpgradeRepresentative070Code, oneTwoTwoUpgradeRepresentative071Code,
          oneTwoTwoUpgradeRepresentative072Code, oneTwoTwoUpgradeRepresentative073Code,
          oneTwoTwoUpgradeRepresentative074Code])
        (![oneTwoTwoUpgradeRepresentative075Code, oneTwoTwoUpgradeRepresentative076Code,
          oneTwoTwoUpgradeRepresentative077Code, oneTwoTwoUpgradeRepresentative078Code,
          oneTwoTwoUpgradeRepresentative079Code, oneTwoTwoUpgradeRepresentative080Code,
          oneTwoTwoUpgradeRepresentative081Code, oneTwoTwoUpgradeRepresentative082Code,
          oneTwoTwoUpgradeRepresentative083Code, oneTwoTwoUpgradeRepresentative084Code,
          oneTwoTwoUpgradeRepresentative085Code, oneTwoTwoUpgradeRepresentative086Code,
          oneTwoTwoUpgradeRepresentative087Code, oneTwoTwoUpgradeRepresentative088Code,
          oneTwoTwoUpgradeRepresentative089Code]))
      (Fin.append
        (![oneTwoTwoUpgradeRepresentative090Code, oneTwoTwoUpgradeRepresentative091Code,
          oneTwoTwoUpgradeRepresentative092Code, oneTwoTwoUpgradeRepresentative093Code,
          oneTwoTwoUpgradeRepresentative094Code, oneTwoTwoUpgradeRepresentative095Code,
          oneTwoTwoUpgradeRepresentative096Code, oneTwoTwoUpgradeRepresentative097Code,
          oneTwoTwoUpgradeRepresentative098Code, oneTwoTwoUpgradeRepresentative099Code,
          oneTwoTwoUpgradeRepresentative100Code, oneTwoTwoUpgradeRepresentative101Code,
          oneTwoTwoUpgradeRepresentative102Code, oneTwoTwoUpgradeRepresentative103Code,
          oneTwoTwoUpgradeRepresentative104Code])
        (![oneTwoTwoUpgradeRepresentative105Code, oneTwoTwoUpgradeRepresentative106Code,
          oneTwoTwoUpgradeRepresentative107Code, oneTwoTwoUpgradeRepresentative108Code,
          oneTwoTwoUpgradeRepresentative109Code, oneTwoTwoUpgradeRepresentative110Code,
          oneTwoTwoUpgradeRepresentative111Code, oneTwoTwoUpgradeRepresentative112Code,
          oneTwoTwoUpgradeRepresentative113Code, oneTwoTwoUpgradeRepresentative114Code,
          oneTwoTwoUpgradeRepresentative115Code, oneTwoTwoUpgradeRepresentative116Code,
          oneTwoTwoUpgradeRepresentative117Code, oneTwoTwoUpgradeRepresentative118Code,
          oneTwoTwoUpgradeRepresentative119Code, oneTwoTwoUpgradeRepresentative120Code])))

theorem oneTwoTwoUpgradeRepresentative_universal (i : Fin 121) :
    Universal (oneTwoTwoUpgradeForm (oneTwoTwoUpgradeRepresentativeCodes i)) :=
  by
  fin_cases i
  · exact oneTwoTwoUpgradeRepresentative000.universal
  · exact oneTwoTwoUpgradeRepresentative001.universal
  · exact oneTwoTwoUpgradeRepresentative002.universal
  · exact oneTwoTwoUpgradeRepresentative003.universal
  · exact oneTwoTwoUpgradeRepresentative004.universal
  · exact oneTwoTwoUpgradeRepresentative005.universal
  · exact oneTwoTwoUpgradeRepresentative006.universal
  · exact oneTwoTwoUpgradeRepresentative007.universal
  · exact oneTwoTwoUpgradeRepresentative008.universal
  · exact oneTwoTwoUpgradeRepresentative009.universal
  · exact oneTwoTwoUpgradeRepresentative010.universal
  · exact oneTwoTwoUpgradeRepresentative011.universal
  · exact oneTwoTwoUpgradeRepresentative012.universal
  · exact oneTwoTwoUpgradeRepresentative013.universal
  · exact oneTwoTwoUpgradeRepresentative014.universal
  · exact oneTwoTwoUpgradeRepresentative015.universal
  · exact oneTwoTwoUpgradeRepresentative016.universal
  · exact oneTwoTwoUpgradeRepresentative017.universal
  · exact oneTwoTwoUpgradeRepresentative018.universal
  · exact oneTwoTwoUpgradeRepresentative019.universal
  · exact oneTwoTwoUpgradeRepresentative020.universal
  · exact oneTwoTwoUpgradeRepresentative021.universal
  · exact oneTwoTwoUpgradeRepresentative022.universal
  · exact oneTwoTwoUpgradeRepresentative023.universal
  · exact oneTwoTwoUpgradeRepresentative024.universal
  · exact oneTwoTwoUpgradeRepresentative025.universal
  · exact oneTwoTwoUpgradeRepresentative026.universal
  · exact oneTwoTwoUpgradeRepresentative027.universal
  · exact oneTwoTwoUpgradeRepresentative028.universal
  · exact oneTwoTwoUpgradeRepresentative029.universal
  · exact oneTwoTwoUpgradeRepresentative030.universal
  · exact oneTwoTwoUpgradeRepresentative031.universal
  · exact oneTwoTwoUpgradeRepresentative032.universal
  · exact oneTwoTwoUpgradeRepresentative033.universal
  · exact oneTwoTwoUpgradeRepresentative034.universal
  · exact oneTwoTwoUpgradeRepresentative035.universal
  · exact oneTwoTwoUpgradeRepresentative036.universal
  · exact oneTwoTwoUpgradeRepresentative037.universal
  · exact oneTwoTwoUpgradeRepresentative038.universal
  · exact oneTwoTwoUpgradeRepresentative039.universal
  · exact oneTwoTwoUpgradeRepresentative040.universal
  · exact oneTwoTwoUpgradeRepresentative041.universal
  · exact oneTwoTwoUpgradeRepresentative042.universal
  · exact oneTwoTwoUpgradeRepresentative043.universal
  · exact oneTwoTwoUpgradeRepresentative044.universal
  · exact oneTwoTwoUpgradeRepresentative045.universal
  · exact oneTwoTwoUpgradeRepresentative046.universal
  · exact oneTwoTwoUpgradeRepresentative047.universal
  · exact oneTwoTwoUpgradeRepresentative048.universal
  · exact oneTwoTwoUpgradeRepresentative049.universal
  · exact oneTwoTwoUpgradeRepresentative050.universal
  · exact oneTwoTwoUpgradeRepresentative051.universal
  · exact oneTwoTwoUpgradeRepresentative052.universal
  · exact oneTwoTwoUpgradeRepresentative053.universal
  · exact oneTwoTwoUpgradeRepresentative054.universal
  · exact oneTwoTwoUpgradeRepresentative055.universal
  · exact oneTwoTwoUpgradeRepresentative056.universal
  · exact oneTwoTwoUpgradeRepresentative057.universal
  · exact oneTwoTwoUpgradeRepresentative058.universal
  · exact oneTwoTwoUpgradeRepresentative059.universal
  · exact oneTwoTwoUpgradeRepresentative060.universal
  · exact oneTwoTwoUpgradeRepresentative061.universal
  · exact oneTwoTwoUpgradeRepresentative062.universal
  · exact oneTwoTwoUpgradeRepresentative063.universal
  · exact oneTwoTwoUpgradeRepresentative064.universal
  · exact oneTwoTwoUpgradeRepresentative065.universal
  · exact oneTwoTwoUpgradeRepresentative066.universal
  · exact oneTwoTwoUpgradeRepresentative067.universal
  · exact oneTwoTwoUpgradeRepresentative068.universal
  · exact oneTwoTwoUpgradeRepresentative069.universal
  · exact oneTwoTwoUpgradeRepresentative070.universal
  · exact oneTwoTwoUpgradeRepresentative071.universal
  · exact oneTwoTwoUpgradeRepresentative072.universal
  · exact oneTwoTwoUpgradeRepresentative073.universal
  · exact oneTwoTwoUpgradeRepresentative074.universal
  · exact oneTwoTwoUpgradeRepresentative075.universal
  · exact oneTwoTwoUpgradeRepresentative076.universal
  · exact oneTwoTwoUpgradeRepresentative077.universal
  · exact oneTwoTwoUpgradeRepresentative078.universal
  · exact oneTwoTwoUpgradeRepresentative079.universal
  · exact oneTwoTwoUpgradeRepresentative080.universal
  · exact oneTwoTwoUpgradeRepresentative081.universal
  · exact oneTwoTwoUpgradeRepresentative082.universal
  · exact oneTwoTwoUpgradeRepresentative083.universal
  · exact oneTwoTwoUpgradeRepresentative084.universal
  · exact oneTwoTwoUpgradeRepresentative085.universal
  · exact oneTwoTwoUpgradeRepresentative086.universal
  · exact oneTwoTwoUpgradeRepresentative087.universal
  · exact oneTwoTwoUpgradeRepresentative088.universal
  · exact oneTwoTwoUpgradeRepresentative089.universal
  · exact oneTwoTwoUpgradeRepresentative090.universal
  · exact oneTwoTwoUpgradeRepresentative091.universal
  · exact oneTwoTwoUpgradeRepresentative092.universal
  · exact oneTwoTwoUpgradeRepresentative093.universal
  · exact oneTwoTwoUpgradeRepresentative094.universal
  · exact oneTwoTwoUpgradeRepresentative095.universal
  · exact oneTwoTwoUpgradeRepresentative096.universal
  · exact oneTwoTwoUpgradeRepresentative097.universal
  · exact oneTwoTwoUpgradeRepresentative098.universal
  · exact oneTwoTwoUpgradeRepresentative099.universal
  · exact oneTwoTwoUpgradeRepresentative100.universal
  · exact oneTwoTwoUpgradeRepresentative101.universal
  · exact oneTwoTwoUpgradeRepresentative102.universal
  · exact oneTwoTwoUpgradeRepresentative103.universal
  · exact oneTwoTwoUpgradeRepresentative104.universal
  · exact oneTwoTwoUpgradeRepresentative105.universal
  · exact oneTwoTwoUpgradeRepresentative106.universal
  · exact oneTwoTwoUpgradeRepresentative107.universal
  · exact oneTwoTwoUpgradeRepresentative108.universal
  · exact oneTwoTwoUpgradeRepresentative109.universal
  · exact oneTwoTwoUpgradeRepresentative110.universal
  · exact oneTwoTwoUpgradeRepresentative111.universal
  · exact oneTwoTwoUpgradeRepresentative112.universal
  · exact oneTwoTwoUpgradeRepresentative113.universal
  · exact oneTwoTwoUpgradeRepresentative114.universal
  · exact oneTwoTwoUpgradeRepresentative115.universal
  · exact oneTwoTwoUpgradeRepresentative116.universal
  · exact oneTwoTwoUpgradeRepresentative117.universal
  · exact oneTwoTwoUpgradeRepresentative118.universal
  · exact oneTwoTwoUpgradeRepresentative119.universal
  · exact oneTwoTwoUpgradeRepresentative120.universal

/-- The one two two upgrade signed permutations data used in the quadratic-form certificates. -/
def oneTwoTwoUpgradeSignedPermutations : Fin 16 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]]

/-- The one two two upgrade lookup 00 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At00 k).1))
            (oneTwoTwoUpgradeMatrix (0, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At01 k).1))
            (oneTwoTwoUpgradeMatrix (0, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At02 k).1))
            (oneTwoTwoUpgradeMatrix (0, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At03 k).1))
            (oneTwoTwoUpgradeMatrix (0, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At04 k).1))
            (oneTwoTwoUpgradeMatrix (0, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 15), (118, 14), (120, 14),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At05 k).1))
            (oneTwoTwoUpgradeMatrix (0, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 7), (119, 7), (117, 14), (119, 6),
    (120, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At06 k).1))
            (oneTwoTwoUpgradeMatrix (0, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (118, 5), (117, 5), (116, 4), (117, 4),
    (118, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At07 k).1))
            (oneTwoTwoUpgradeMatrix (0, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 5), (119, 5), (117, 12), (119, 4),
    (120, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At08 k).1))
            (oneTwoTwoUpgradeMatrix (0, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 13), (118, 12), (120, 12),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At09 k).1))
            (oneTwoTwoUpgradeMatrix (0, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At10 k).1))
            (oneTwoTwoUpgradeMatrix (0, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At11 k).1))
            (oneTwoTwoUpgradeMatrix (0, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At12 k).1))
            (oneTwoTwoUpgradeMatrix (0, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At13 k).1))
            (oneTwoTwoUpgradeMatrix (0, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 00 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup00At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup00At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup00At14 k).1))
            (oneTwoTwoUpgradeMatrix (0, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At00 k).1))
            (oneTwoTwoUpgradeMatrix (1, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At01 k).1))
            (oneTwoTwoUpgradeMatrix (1, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At02 k).1))
            (oneTwoTwoUpgradeMatrix (1, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (114, 15), (111, 15), (107, 14), (111, 14),
    (114, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At03 k).1))
            (oneTwoTwoUpgradeMatrix (1, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (115, 7), (113, 15), (110, 15), (106, 14), (110, 14),
    (113, 14), (115, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At04 k).1))
            (oneTwoTwoUpgradeMatrix (1, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (114, 7), (113, 7), (112, 7), (109, 15), (105, 14), (109, 14),
    (112, 6), (113, 6), (114, 6), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At05 k).1))
            (oneTwoTwoUpgradeMatrix (1, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (111, 7), (110, 7), (109, 7), (108, 7), (104, 14), (108, 6),
    (109, 6), (110, 6), (111, 6), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At06 k).1))
            (oneTwoTwoUpgradeMatrix (1, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (107, 5), (106, 5), (105, 5), (104, 5), (103, 4), (104, 4),
    (105, 4), (106, 4), (107, 4), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At07 k).1))
            (oneTwoTwoUpgradeMatrix (1, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (111, 5), (110, 5), (109, 5), (108, 5), (104, 12), (108, 4),
    (109, 4), (110, 4), (111, 4), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At08 k).1))
            (oneTwoTwoUpgradeMatrix (1, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (114, 5), (113, 5), (112, 5), (109, 13), (105, 12), (109, 12),
    (112, 4), (113, 4), (114, 4), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At09 k).1))
            (oneTwoTwoUpgradeMatrix (1, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (115, 5), (113, 13), (110, 13), (106, 12), (110, 12),
    (113, 12), (115, 4), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At10 k).1))
            (oneTwoTwoUpgradeMatrix (1, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (114, 13), (111, 13), (107, 12), (111, 12),
    (114, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At11 k).1))
            (oneTwoTwoUpgradeMatrix (1, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At12 k).1))
            (oneTwoTwoUpgradeMatrix (1, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At13 k).1))
            (oneTwoTwoUpgradeMatrix (1, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 01 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup01At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup01At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (1, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup01At14 k).1))
            (oneTwoTwoUpgradeMatrix (1, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup01At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At00 k).1))
            (oneTwoTwoUpgradeMatrix (2, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (94, 15), (88, 14), (94, 14), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At01 k).1))
            (oneTwoTwoUpgradeMatrix (2, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (101, 15), (98, 15), (93, 15), (87, 14), (93, 14),
    (98, 14), (101, 14), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At02 k).1))
            (oneTwoTwoUpgradeMatrix (2, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (102, 7), (100, 15), (97, 15), (92, 15), (86, 14), (92, 14),
    (97, 14), (100, 14), (102, 6), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At03 k).1))
            (oneTwoTwoUpgradeMatrix (2, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (101, 7), (100, 7), (99, 7), (96, 15), (91, 15), (85, 14), (91, 14),
    (96, 14), (99, 6), (100, 6), (101, 6), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At04 k).1))
            (oneTwoTwoUpgradeMatrix (2, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (98, 7), (97, 7), (96, 7), (95, 7), (90, 15), (84, 14), (90, 14),
    (95, 6), (96, 6), (97, 6), (98, 6), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At05 k).1))
            (oneTwoTwoUpgradeMatrix (2, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (94, 7), (93, 7), (92, 7), (91, 7), (90, 7), (89, 7), (83, 14), (89, 6),
    (90, 6), (91, 6), (92, 6), (93, 6), (94, 6), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At06 k).1))
            (oneTwoTwoUpgradeMatrix (2, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (88, 5), (87, 5), (86, 5), (85, 5), (84, 5), (83, 5), (82, 4), (83, 4),
    (84, 4), (85, 4), (86, 4), (87, 4), (88, 4), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At07 k).1))
            (oneTwoTwoUpgradeMatrix (2, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (94, 5), (93, 5), (92, 5), (91, 5), (90, 5), (89, 5), (83, 12), (89, 4),
    (90, 4), (91, 4), (92, 4), (93, 4), (94, 4), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At08 k).1))
            (oneTwoTwoUpgradeMatrix (2, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (98, 5), (97, 5), (96, 5), (95, 5), (90, 13), (84, 12), (90, 12),
    (95, 4), (96, 4), (97, 4), (98, 4), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At09 k).1))
            (oneTwoTwoUpgradeMatrix (2, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (101, 5), (100, 5), (99, 5), (96, 13), (91, 13), (85, 12), (91, 12),
    (96, 12), (99, 4), (100, 4), (101, 4), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At10 k).1))
            (oneTwoTwoUpgradeMatrix (2, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (102, 5), (100, 13), (97, 13), (92, 13), (86, 12), (92, 12),
    (97, 12), (100, 12), (102, 4), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At11 k).1))
            (oneTwoTwoUpgradeMatrix (2, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (101, 13), (98, 13), (93, 13), (87, 12), (93, 12),
    (98, 12), (101, 12), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At12 k).1))
            (oneTwoTwoUpgradeMatrix (2, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (94, 13), (88, 12), (94, 12), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At13 k).1))
            (oneTwoTwoUpgradeMatrix (2, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 02 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup02At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup02At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (2, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup02At14 k).1))
            (oneTwoTwoUpgradeMatrix (2, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup02At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At00 k).1))
            (oneTwoTwoUpgradeMatrix (3, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (79, 15), (75, 15), (70, 15), (64, 14), (70, 14),
    (75, 14), (79, 14), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At01 k).1))
            (oneTwoTwoUpgradeMatrix (3, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (81, 15), (78, 15), (74, 15), (69, 15), (63, 14), (69, 14),
    (74, 14), (78, 14), (81, 14), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At02 k).1))
            (oneTwoTwoUpgradeMatrix (3, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (81, 7), (80, 7), (77, 15), (73, 15), (68, 15), (62, 14), (68, 14),
    (73, 14), (77, 14), (80, 6), (81, 6), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At03 k).1))
            (oneTwoTwoUpgradeMatrix (3, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (79, 7), (78, 7), (77, 7), (76, 7), (72, 15), (67, 15), (61, 14), (67, 14),
    (72, 14), (76, 6), (77, 6), (78, 6), (79, 6), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At04 k).1))
            (oneTwoTwoUpgradeMatrix (3, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (75, 7), (74, 7), (73, 7), (72, 7), (71, 7), (66, 15), (60, 14), (66, 14),
    (71, 6), (72, 6), (73, 6), (74, 6), (75, 6), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At05 k).1))
            (oneTwoTwoUpgradeMatrix (3, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (70, 7), (69, 7), (68, 7), (67, 7), (66, 7), (65, 7), (59, 14), (65, 6),
    (66, 6), (67, 6), (68, 6), (69, 6), (70, 6), (0, 0)]

theorem oneTwoTwoUpgradeLookup03At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (3, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup03At06 k).1))
            (oneTwoTwoUpgradeMatrix (3, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 03 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup03At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (64, 5), (63, 5), (62, 5), (61, 5), (60, 5), (59, 5), (58, 4), (59, 4),
    (60, 4), (61, 4), (62, 4), (63, 4), (64, 4), (0, 0)]

end Freely290
