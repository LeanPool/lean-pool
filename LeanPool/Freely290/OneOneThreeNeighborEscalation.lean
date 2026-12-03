/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneOneThreeNeighborUpgrades00
public import LeanPool.Freely290.GeneratedOneOneThreeNeighborUpgrades01
public import LeanPool.Freely290.GeneratedOneOneThreeNeighborUpgrades02
public import LeanPool.Freely290.GeneratedOneOneThreeNeighborUpgrades03

/-! # One one three neighbor escalation -/


@[expose] public section

namespace Freely290

/-- Look up the coefficient code by its representative index. -/
def oneOneThreeNeighborUpgradeRepresentativeCodes : Fin 140 → OneOneThreeNeighborUpgradeCode :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (![oneOneThreeNeighborUpgradeRepresentative000Code,
            oneOneThreeNeighborUpgradeRepresentative001Code,
            oneOneThreeNeighborUpgradeRepresentative002Code,
            oneOneThreeNeighborUpgradeRepresentative003Code,
            oneOneThreeNeighborUpgradeRepresentative004Code,
            oneOneThreeNeighborUpgradeRepresentative005Code,
            oneOneThreeNeighborUpgradeRepresentative006Code,
            oneOneThreeNeighborUpgradeRepresentative007Code])
          (![oneOneThreeNeighborUpgradeRepresentative008Code,
            oneOneThreeNeighborUpgradeRepresentative009Code,
            oneOneThreeNeighborUpgradeRepresentative010Code,
            oneOneThreeNeighborUpgradeRepresentative011Code,
            oneOneThreeNeighborUpgradeRepresentative012Code,
            oneOneThreeNeighborUpgradeRepresentative013Code,
            oneOneThreeNeighborUpgradeRepresentative014Code,
            oneOneThreeNeighborUpgradeRepresentative015Code,
            oneOneThreeNeighborUpgradeRepresentative016Code]))
        (Fin.append
          (![oneOneThreeNeighborUpgradeRepresentative017Code,
            oneOneThreeNeighborUpgradeRepresentative018Code,
            oneOneThreeNeighborUpgradeRepresentative019Code,
            oneOneThreeNeighborUpgradeRepresentative020Code,
            oneOneThreeNeighborUpgradeRepresentative021Code,
            oneOneThreeNeighborUpgradeRepresentative022Code,
            oneOneThreeNeighborUpgradeRepresentative023Code,
            oneOneThreeNeighborUpgradeRepresentative024Code,
            oneOneThreeNeighborUpgradeRepresentative025Code])
          (![oneOneThreeNeighborUpgradeRepresentative026Code,
            oneOneThreeNeighborUpgradeRepresentative027Code,
            oneOneThreeNeighborUpgradeRepresentative028Code,
            oneOneThreeNeighborUpgradeRepresentative029Code,
            oneOneThreeNeighborUpgradeRepresentative030Code,
            oneOneThreeNeighborUpgradeRepresentative031Code,
            oneOneThreeNeighborUpgradeRepresentative032Code,
            oneOneThreeNeighborUpgradeRepresentative033Code,
            oneOneThreeNeighborUpgradeRepresentative034Code])))
      (Fin.append
        (Fin.append
          (![oneOneThreeNeighborUpgradeRepresentative035Code,
            oneOneThreeNeighborUpgradeRepresentative036Code,
            oneOneThreeNeighborUpgradeRepresentative037Code,
            oneOneThreeNeighborUpgradeRepresentative038Code,
            oneOneThreeNeighborUpgradeRepresentative039Code,
            oneOneThreeNeighborUpgradeRepresentative040Code,
            oneOneThreeNeighborUpgradeRepresentative041Code,
            oneOneThreeNeighborUpgradeRepresentative042Code])
          (![oneOneThreeNeighborUpgradeRepresentative043Code,
            oneOneThreeNeighborUpgradeRepresentative044Code,
            oneOneThreeNeighborUpgradeRepresentative045Code,
            oneOneThreeNeighborUpgradeRepresentative046Code,
            oneOneThreeNeighborUpgradeRepresentative047Code,
            oneOneThreeNeighborUpgradeRepresentative048Code,
            oneOneThreeNeighborUpgradeRepresentative049Code,
            oneOneThreeNeighborUpgradeRepresentative050Code,
            oneOneThreeNeighborUpgradeRepresentative051Code]))
        (Fin.append
          (![oneOneThreeNeighborUpgradeRepresentative052Code,
            oneOneThreeNeighborUpgradeRepresentative053Code,
            oneOneThreeNeighborUpgradeRepresentative054Code,
            oneOneThreeNeighborUpgradeRepresentative055Code,
            oneOneThreeNeighborUpgradeRepresentative056Code,
            oneOneThreeNeighborUpgradeRepresentative057Code,
            oneOneThreeNeighborUpgradeRepresentative058Code,
            oneOneThreeNeighborUpgradeRepresentative059Code,
            oneOneThreeNeighborUpgradeRepresentative060Code])
          (![oneOneThreeNeighborUpgradeRepresentative061Code,
            oneOneThreeNeighborUpgradeRepresentative062Code,
            oneOneThreeNeighborUpgradeRepresentative063Code,
            oneOneThreeNeighborUpgradeRepresentative064Code,
            oneOneThreeNeighborUpgradeRepresentative065Code,
            oneOneThreeNeighborUpgradeRepresentative066Code,
            oneOneThreeNeighborUpgradeRepresentative067Code,
            oneOneThreeNeighborUpgradeRepresentative068Code,
            oneOneThreeNeighborUpgradeRepresentative069Code]))))
    (Fin.append
      (Fin.append
        (Fin.append
          (![oneOneThreeNeighborUpgradeRepresentative070Code,
            oneOneThreeNeighborUpgradeRepresentative071Code,
            oneOneThreeNeighborUpgradeRepresentative072Code,
            oneOneThreeNeighborUpgradeRepresentative073Code,
            oneOneThreeNeighborUpgradeRepresentative074Code,
            oneOneThreeNeighborUpgradeRepresentative075Code,
            oneOneThreeNeighborUpgradeRepresentative076Code,
            oneOneThreeNeighborUpgradeRepresentative077Code])
          (![oneOneThreeNeighborUpgradeRepresentative078Code,
            oneOneThreeNeighborUpgradeRepresentative079Code,
            oneOneThreeNeighborUpgradeRepresentative080Code,
            oneOneThreeNeighborUpgradeRepresentative081Code,
            oneOneThreeNeighborUpgradeRepresentative082Code,
            oneOneThreeNeighborUpgradeRepresentative083Code,
            oneOneThreeNeighborUpgradeRepresentative084Code,
            oneOneThreeNeighborUpgradeRepresentative085Code,
            oneOneThreeNeighborUpgradeRepresentative086Code]))
        (Fin.append
          (![oneOneThreeNeighborUpgradeRepresentative087Code,
            oneOneThreeNeighborUpgradeRepresentative088Code,
            oneOneThreeNeighborUpgradeRepresentative089Code,
            oneOneThreeNeighborUpgradeRepresentative090Code,
            oneOneThreeNeighborUpgradeRepresentative091Code,
            oneOneThreeNeighborUpgradeRepresentative092Code,
            oneOneThreeNeighborUpgradeRepresentative093Code,
            oneOneThreeNeighborUpgradeRepresentative094Code,
            oneOneThreeNeighborUpgradeRepresentative095Code])
          (![oneOneThreeNeighborUpgradeRepresentative096Code,
            oneOneThreeNeighborUpgradeRepresentative097Code,
            oneOneThreeNeighborUpgradeRepresentative098Code,
            oneOneThreeNeighborUpgradeRepresentative099Code,
            oneOneThreeNeighborUpgradeRepresentative100Code,
            oneOneThreeNeighborUpgradeRepresentative101Code,
            oneOneThreeNeighborUpgradeRepresentative102Code,
            oneOneThreeNeighborUpgradeRepresentative103Code,
            oneOneThreeNeighborUpgradeRepresentative104Code])))
      (Fin.append
        (Fin.append
          (![oneOneThreeNeighborUpgradeRepresentative105Code,
            oneOneThreeNeighborUpgradeRepresentative106Code,
            oneOneThreeNeighborUpgradeRepresentative107Code,
            oneOneThreeNeighborUpgradeRepresentative108Code,
            oneOneThreeNeighborUpgradeRepresentative109Code,
            oneOneThreeNeighborUpgradeRepresentative110Code,
            oneOneThreeNeighborUpgradeRepresentative111Code,
            oneOneThreeNeighborUpgradeRepresentative112Code])
          (![oneOneThreeNeighborUpgradeRepresentative113Code,
            oneOneThreeNeighborUpgradeRepresentative114Code,
            oneOneThreeNeighborUpgradeRepresentative115Code,
            oneOneThreeNeighborUpgradeRepresentative116Code,
            oneOneThreeNeighborUpgradeRepresentative117Code,
            oneOneThreeNeighborUpgradeRepresentative118Code,
            oneOneThreeNeighborUpgradeRepresentative119Code,
            oneOneThreeNeighborUpgradeRepresentative120Code,
            oneOneThreeNeighborUpgradeRepresentative121Code]))
        (Fin.append
          (![oneOneThreeNeighborUpgradeRepresentative122Code,
            oneOneThreeNeighborUpgradeRepresentative123Code,
            oneOneThreeNeighborUpgradeRepresentative124Code,
            oneOneThreeNeighborUpgradeRepresentative125Code,
            oneOneThreeNeighborUpgradeRepresentative126Code,
            oneOneThreeNeighborUpgradeRepresentative127Code,
            oneOneThreeNeighborUpgradeRepresentative128Code,
            oneOneThreeNeighborUpgradeRepresentative129Code,
            oneOneThreeNeighborUpgradeRepresentative130Code])
          (![oneOneThreeNeighborUpgradeRepresentative131Code,
            oneOneThreeNeighborUpgradeRepresentative132Code,
            oneOneThreeNeighborUpgradeRepresentative133Code,
            oneOneThreeNeighborUpgradeRepresentative134Code,
            oneOneThreeNeighborUpgradeRepresentative135Code,
            oneOneThreeNeighborUpgradeRepresentative136Code,
            oneOneThreeNeighborUpgradeRepresentative137Code,
            oneOneThreeNeighborUpgradeRepresentative138Code,
            oneOneThreeNeighborUpgradeRepresentative139Code]))))

theorem oneOneThreeNeighborUpgradeRepresentative_universal (i : Fin 140) :
    Universal
      (oneOneThreeNeighborUpgradeForm
        (oneOneThreeNeighborUpgradeRepresentativeCodes i)) :=
  by
  fin_cases i
  · exact oneOneThreeNeighborUpgradeRepresentative000.universal
  · exact oneOneThreeNeighborUpgradeRepresentative001.universal
  · exact oneOneThreeNeighborUpgradeRepresentative002.universal
  · exact oneOneThreeNeighborUpgradeRepresentative003.universal
  · exact oneOneThreeNeighborUpgradeRepresentative004.universal
  · exact oneOneThreeNeighborUpgradeRepresentative005.universal
  · exact oneOneThreeNeighborUpgradeRepresentative006.universal
  · exact oneOneThreeNeighborUpgradeRepresentative007.universal
  · exact oneOneThreeNeighborUpgradeRepresentative008.universal
  · exact oneOneThreeNeighborUpgradeRepresentative009.universal
  · exact oneOneThreeNeighborUpgradeRepresentative010.universal
  · exact oneOneThreeNeighborUpgradeRepresentative011.universal
  · exact oneOneThreeNeighborUpgradeRepresentative012.universal
  · exact oneOneThreeNeighborUpgradeRepresentative013.universal
  · exact oneOneThreeNeighborUpgradeRepresentative014.universal
  · exact oneOneThreeNeighborUpgradeRepresentative015.universal
  · exact oneOneThreeNeighborUpgradeRepresentative016.universal
  · exact oneOneThreeNeighborUpgradeRepresentative017.universal
  · exact oneOneThreeNeighborUpgradeRepresentative018.universal
  · exact oneOneThreeNeighborUpgradeRepresentative019.universal
  · exact oneOneThreeNeighborUpgradeRepresentative020.universal
  · exact oneOneThreeNeighborUpgradeRepresentative021.universal
  · exact oneOneThreeNeighborUpgradeRepresentative022.universal
  · exact oneOneThreeNeighborUpgradeRepresentative023.universal
  · exact oneOneThreeNeighborUpgradeRepresentative024.universal
  · exact oneOneThreeNeighborUpgradeRepresentative025.universal
  · exact oneOneThreeNeighborUpgradeRepresentative026.universal
  · exact oneOneThreeNeighborUpgradeRepresentative027.universal
  · exact oneOneThreeNeighborUpgradeRepresentative028.universal
  · exact oneOneThreeNeighborUpgradeRepresentative029.universal
  · exact oneOneThreeNeighborUpgradeRepresentative030.universal
  · exact oneOneThreeNeighborUpgradeRepresentative031.universal
  · exact oneOneThreeNeighborUpgradeRepresentative032.universal
  · exact oneOneThreeNeighborUpgradeRepresentative033.universal
  · exact oneOneThreeNeighborUpgradeRepresentative034.universal
  · exact oneOneThreeNeighborUpgradeRepresentative035.universal
  · exact oneOneThreeNeighborUpgradeRepresentative036.universal
  · exact oneOneThreeNeighborUpgradeRepresentative037.universal
  · exact oneOneThreeNeighborUpgradeRepresentative038.universal
  · exact oneOneThreeNeighborUpgradeRepresentative039.universal
  · exact oneOneThreeNeighborUpgradeRepresentative040.universal
  · exact oneOneThreeNeighborUpgradeRepresentative041.universal
  · exact oneOneThreeNeighborUpgradeRepresentative042.universal
  · exact oneOneThreeNeighborUpgradeRepresentative043.universal
  · exact oneOneThreeNeighborUpgradeRepresentative044.universal
  · exact oneOneThreeNeighborUpgradeRepresentative045.universal
  · exact oneOneThreeNeighborUpgradeRepresentative046.universal
  · exact oneOneThreeNeighborUpgradeRepresentative047.universal
  · exact oneOneThreeNeighborUpgradeRepresentative048.universal
  · exact oneOneThreeNeighborUpgradeRepresentative049.universal
  · exact oneOneThreeNeighborUpgradeRepresentative050.universal
  · exact oneOneThreeNeighborUpgradeRepresentative051.universal
  · exact oneOneThreeNeighborUpgradeRepresentative052.universal
  · exact oneOneThreeNeighborUpgradeRepresentative053.universal
  · exact oneOneThreeNeighborUpgradeRepresentative054.universal
  · exact oneOneThreeNeighborUpgradeRepresentative055.universal
  · exact oneOneThreeNeighborUpgradeRepresentative056.universal
  · exact oneOneThreeNeighborUpgradeRepresentative057.universal
  · exact oneOneThreeNeighborUpgradeRepresentative058.universal
  · exact oneOneThreeNeighborUpgradeRepresentative059.universal
  · exact oneOneThreeNeighborUpgradeRepresentative060.universal
  · exact oneOneThreeNeighborUpgradeRepresentative061.universal
  · exact oneOneThreeNeighborUpgradeRepresentative062.universal
  · exact oneOneThreeNeighborUpgradeRepresentative063.universal
  · exact oneOneThreeNeighborUpgradeRepresentative064.universal
  · exact oneOneThreeNeighborUpgradeRepresentative065.universal
  · exact oneOneThreeNeighborUpgradeRepresentative066.universal
  · exact oneOneThreeNeighborUpgradeRepresentative067.universal
  · exact oneOneThreeNeighborUpgradeRepresentative068.universal
  · exact oneOneThreeNeighborUpgradeRepresentative069.universal
  · exact oneOneThreeNeighborUpgradeRepresentative070.universal
  · exact oneOneThreeNeighborUpgradeRepresentative071.universal
  · exact oneOneThreeNeighborUpgradeRepresentative072.universal
  · exact oneOneThreeNeighborUpgradeRepresentative073.universal
  · exact oneOneThreeNeighborUpgradeRepresentative074.universal
  · exact oneOneThreeNeighborUpgradeRepresentative075.universal
  · exact oneOneThreeNeighborUpgradeRepresentative076.universal
  · exact oneOneThreeNeighborUpgradeRepresentative077.universal
  · exact oneOneThreeNeighborUpgradeRepresentative078.universal
  · exact oneOneThreeNeighborUpgradeRepresentative079.universal
  · exact oneOneThreeNeighborUpgradeRepresentative080.universal
  · exact oneOneThreeNeighborUpgradeRepresentative081.universal
  · exact oneOneThreeNeighborUpgradeRepresentative082.universal
  · exact oneOneThreeNeighborUpgradeRepresentative083.universal
  · exact oneOneThreeNeighborUpgradeRepresentative084.universal
  · exact oneOneThreeNeighborUpgradeRepresentative085.universal
  · exact oneOneThreeNeighborUpgradeRepresentative086.universal
  · exact oneOneThreeNeighborUpgradeRepresentative087.universal
  · exact oneOneThreeNeighborUpgradeRepresentative088.universal
  · exact oneOneThreeNeighborUpgradeRepresentative089.universal
  · exact oneOneThreeNeighborUpgradeRepresentative090.universal
  · exact oneOneThreeNeighborUpgradeRepresentative091.universal
  · exact oneOneThreeNeighborUpgradeRepresentative092.universal
  · exact oneOneThreeNeighborUpgradeRepresentative093.universal
  · exact oneOneThreeNeighborUpgradeRepresentative094.universal
  · exact oneOneThreeNeighborUpgradeRepresentative095.universal
  · exact oneOneThreeNeighborUpgradeRepresentative096.universal
  · exact oneOneThreeNeighborUpgradeRepresentative097.universal
  · exact oneOneThreeNeighborUpgradeRepresentative098.universal
  · exact oneOneThreeNeighborUpgradeRepresentative099.universal
  · exact oneOneThreeNeighborUpgradeRepresentative100.universal
  · exact oneOneThreeNeighborUpgradeRepresentative101.universal
  · exact oneOneThreeNeighborUpgradeRepresentative102.universal
  · exact oneOneThreeNeighborUpgradeRepresentative103.universal
  · exact oneOneThreeNeighborUpgradeRepresentative104.universal
  · exact oneOneThreeNeighborUpgradeRepresentative105.universal
  · exact oneOneThreeNeighborUpgradeRepresentative106.universal
  · exact oneOneThreeNeighborUpgradeRepresentative107.universal
  · exact oneOneThreeNeighborUpgradeRepresentative108.universal
  · exact oneOneThreeNeighborUpgradeRepresentative109.universal
  · exact oneOneThreeNeighborUpgradeRepresentative110.universal
  · exact oneOneThreeNeighborUpgradeRepresentative111.universal
  · exact oneOneThreeNeighborUpgradeRepresentative112.universal
  · exact oneOneThreeNeighborUpgradeRepresentative113.universal
  · exact oneOneThreeNeighborUpgradeRepresentative114.universal
  · exact oneOneThreeNeighborUpgradeRepresentative115.universal
  · exact oneOneThreeNeighborUpgradeRepresentative116.universal
  · exact oneOneThreeNeighborUpgradeRepresentative117.universal
  · exact oneOneThreeNeighborUpgradeRepresentative118.universal
  · exact oneOneThreeNeighborUpgradeRepresentative119.universal
  · exact oneOneThreeNeighborUpgradeRepresentative120.universal
  · exact oneOneThreeNeighborUpgradeRepresentative121.universal
  · exact oneOneThreeNeighborUpgradeRepresentative122.universal
  · exact oneOneThreeNeighborUpgradeRepresentative123.universal
  · exact oneOneThreeNeighborUpgradeRepresentative124.universal
  · exact oneOneThreeNeighborUpgradeRepresentative125.universal
  · exact oneOneThreeNeighborUpgradeRepresentative126.universal
  · exact oneOneThreeNeighborUpgradeRepresentative127.universal
  · exact oneOneThreeNeighborUpgradeRepresentative128.universal
  · exact oneOneThreeNeighborUpgradeRepresentative129.universal
  · exact oneOneThreeNeighborUpgradeRepresentative130.universal
  · exact oneOneThreeNeighborUpgradeRepresentative131.universal
  · exact oneOneThreeNeighborUpgradeRepresentative132.universal
  · exact oneOneThreeNeighborUpgradeRepresentative133.universal
  · exact oneOneThreeNeighborUpgradeRepresentative134.universal
  · exact oneOneThreeNeighborUpgradeRepresentative135.universal
  · exact oneOneThreeNeighborUpgradeRepresentative136.universal
  · exact oneOneThreeNeighborUpgradeRepresentative137.universal
  · exact oneOneThreeNeighborUpgradeRepresentative138.universal
  · exact oneOneThreeNeighborUpgradeRepresentative139.universal

/-- The one one three neighbor upgrade automorphisms data used in the quadratic-form certificates.
-/
def oneOneThreeNeighborUpgradeAutomorphisms : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![-1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, 0, 0], ![0, 1, 0, 0], ![0, 1, -1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, -1, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, -1, 0], ![0, 0, 0, 1]],
    ![![1, 1, 0, 0], ![0, -1, 0, 0], ![0, -1, 1, 0], ![0, 0, 0, 1]],
    ![![1, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]]

/-- The one one three neighbor upgrade lookup 00 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (127, 0),
    (128, 0), (129, 0), (130, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (127, 1), (131, 0), (132, 0),
    (133, 0), (134, 0), (135, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (128, 1), (132, 1), (136, 0),
    (137, 0), (138, 0), (134, 2), (130, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (129, 1), (133, 1), (137, 1), (139, 0),
    (137, 2), (133, 2), (129, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (130, 1), (134, 1), (138, 1), (137, 3), (136, 2),
    (132, 2), (128, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (135, 1), (134, 3), (133, 3), (132, 3), (131, 2),
    (127, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (130, 3), (129, 3), (128, 3), (127, 3), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 00 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup00At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup00At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup00At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (0, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (103, 0), (104, 0), (105, 0), (106, 0), (107, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (108, 0), (109, 0),
    (110, 0), (111, 0), (112, 0), (113, 0), (114, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (103, 1), (109, 1), (115, 0),
    (116, 0), (117, 0), (118, 0), (119, 0), (120, 0), (114, 2), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (104, 1), (110, 1), (116, 1), (121, 0),
    (122, 0), (123, 0), (124, 0), (119, 2), (113, 2), (107, 2), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (105, 1), (111, 1), (117, 1), (122, 1), (125, 0),
    (126, 0), (123, 2), (118, 2), (112, 2), (106, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (106, 1), (112, 1), (118, 1), (123, 1), (126, 1), (125, 2),
    (122, 2), (117, 2), (111, 2), (105, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (107, 1), (113, 1), (119, 1), (124, 1), (123, 3), (122, 3), (121, 2),
    (116, 2), (110, 2), (104, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (114, 1), (120, 1), (119, 3), (118, 3), (117, 3), (116, 3), (115, 2),
    (109, 2), (103, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (114, 3), (113, 3), (112, 3), (111, 3), (110, 3), (109, 3), (108, 2),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (107, 3), (106, 3), (105, 3), (104, 3), (103, 3), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 01 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup01At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup01At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup01At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (1, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (73, 0), (74, 0), (75, 0), (76, 0), (77, 0), (78, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (79, 0), (80, 0),
    (81, 0), (82, 0), (83, 0), (84, 0), (85, 0), (86, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (73, 1), (80, 1), (87, 0), (88, 0),
    (89, 0), (90, 0), (91, 0), (92, 0), (93, 0), (86, 2), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (74, 1), (81, 1), (88, 1), (94, 0), (95, 0),
    (96, 0), (97, 0), (98, 0), (92, 2), (85, 2), (78, 2), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (75, 1), (82, 1), (89, 1), (95, 1), (99, 0), (100, 0),
    (101, 0), (97, 2), (91, 2), (84, 2), (77, 2), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (76, 1), (83, 1), (90, 1), (96, 1), (100, 1), (102, 0),
    (100, 2), (96, 2), (90, 2), (83, 2), (76, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (77, 1), (84, 1), (91, 1), (97, 1), (101, 1), (100, 3), (99, 2),
    (95, 2), (89, 2), (82, 2), (75, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (78, 1), (85, 1), (92, 1), (98, 1), (97, 3), (96, 3), (95, 3), (94, 2),
    (88, 2), (81, 2), (74, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (86, 1), (93, 1), (92, 3), (91, 3), (90, 3), (89, 3), (88, 3), (87, 2),
    (80, 2), (73, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (86, 3), (85, 3), (84, 3), (83, 3), (82, 3), (81, 3), (80, 3), (79, 2),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (78, 3), (77, 3), (76, 3), (75, 3), (74, 3), (73, 3), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 02 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup02At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup02At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup02At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (2, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (38, 0), (39, 0), (40, 0), (41, 0), (42, 0), (43, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (44, 0), (45, 0),
    (46, 0), (47, 0), (48, 0), (49, 0), (50, 0), (51, 0), (52, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (38, 1), (45, 1), (53, 0), (54, 0),
    (55, 0), (56, 0), (57, 0), (58, 0), (59, 0), (60, 0), (52, 2)]

theorem oneOneThreeNeighborUpgradeLookup03At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (39, 1), (46, 1), (54, 1), (61, 0), (62, 0),
    (63, 0), (64, 0), (65, 0), (66, 0), (59, 2), (51, 2), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (40, 1), (47, 1), (55, 1), (62, 1), (67, 0), (68, 0),
    (69, 0), (70, 0), (65, 2), (58, 2), (50, 2), (43, 2), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (41, 1), (48, 1), (56, 1), (63, 1), (68, 1), (71, 0), (72, 0),
    (69, 2), (64, 2), (57, 2), (49, 2), (42, 2), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (42, 1), (49, 1), (57, 1), (64, 1), (69, 1), (72, 1), (71, 2),
    (68, 2), (63, 2), (56, 2), (48, 2), (41, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (43, 1), (50, 1), (58, 1), (65, 1), (70, 1), (69, 3), (68, 3), (67, 2),
    (62, 2), (55, 2), (47, 2), (40, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (51, 1), (59, 1), (66, 1), (65, 3), (64, 3), (63, 3), (62, 3), (61, 2),
    (54, 2), (46, 2), (39, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(52, 1), (60, 1), (59, 3), (58, 3), (57, 3), (56, 3), (55, 3), (54, 3), (53, 2),
    (45, 2), (38, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(52, 3), (51, 3), (50, 3), (49, 3), (48, 3), (47, 3), (46, 3), (45, 3), (44, 2),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (43, 3), (42, 3), (41, 3), (40, 3), (39, 3), (38, 3), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 03 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup03At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup03At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (3, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup03At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (3, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup03At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (34, 2), (27, 2), (18, 2), (6, 2), (7, 1), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (37, 2),
    (33, 2), (26, 2), (17, 2), (5, 2), (8, 1), (19, 1), (28, 1)]

theorem oneOneThreeNeighborUpgradeLookup04At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (37, 3), (36, 2), (32, 2),
    (25, 2), (16, 2), (4, 2), (9, 1), (20, 1), (29, 1), (35, 1)]

theorem oneOneThreeNeighborUpgradeLookup04At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 3), (33, 3), (32, 3), (31, 2), (24, 2),
    (15, 2), (3, 2), (10, 1), (21, 1), (30, 1), (29, 3), (28, 3)]

theorem oneOneThreeNeighborUpgradeLookup04At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (27, 3), (26, 3), (25, 3), (24, 3), (23, 2), (14, 2),
    (2, 2), (11, 1), (22, 1), (21, 3), (20, 3), (19, 3), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (18, 3), (17, 3), (16, 3), (15, 3), (14, 3), (13, 2), (1, 2),
    (12, 1), (11, 3), (10, 3), (9, 3), (8, 3), (7, 3), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (6, 3), (5, 3), (4, 3), (3, 3), (2, 3), (1, 3), (0, 0), (1, 0),
    (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (1, 1), (13, 0), (14, 0),
    (15, 0), (16, 0), (17, 0), (18, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (19, 0), (20, 0), (21, 0), (22, 0), (11, 2), (2, 1), (14, 1), (23, 0),
    (24, 0), (25, 0), (26, 0), (27, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(28, 0), (29, 0), (30, 0), (21, 2), (10, 2), (3, 1), (15, 1), (24, 1), (31, 0),
    (32, 0), (33, 0), (34, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(35, 0), (29, 2), (20, 2), (9, 2), (4, 1), (16, 1), (25, 1), (32, 1), (36, 0),
    (37, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(28, 2), (19, 2), (8, 2), (5, 1), (17, 1), (26, 1), (33, 1), (37, 1), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 04 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup04At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (7, 2), (6, 1), (18, 1), (27, 1), (34, 1), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup04At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (4, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup04At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (4, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup04At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (38, 4), (39, 4), (40, 4), (41, 4), (42, 4), (43, 4), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (44, 4), (45, 4),
    (46, 4), (47, 4), (48, 4), (49, 4), (50, 4), (51, 4), (52, 4)]

theorem oneOneThreeNeighborUpgradeLookup05At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (38, 5), (45, 5), (53, 4), (54, 4),
    (55, 4), (56, 4), (57, 4), (58, 4), (59, 4), (60, 4), (52, 6)]

theorem oneOneThreeNeighborUpgradeLookup05At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (39, 5), (46, 5), (54, 5), (61, 4), (62, 4),
    (63, 4), (64, 4), (65, 4), (66, 4), (59, 6), (51, 6), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (40, 5), (47, 5), (55, 5), (62, 5), (67, 4), (68, 4),
    (69, 4), (70, 4), (65, 6), (58, 6), (50, 6), (43, 6), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (41, 5), (48, 5), (56, 5), (63, 5), (68, 5), (71, 4), (72, 4),
    (69, 6), (64, 6), (57, 6), (49, 6), (42, 6), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (42, 5), (49, 5), (57, 5), (64, 5), (69, 5), (72, 5), (71, 6),
    (68, 6), (63, 6), (56, 6), (48, 6), (41, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (43, 5), (50, 5), (58, 5), (65, 5), (70, 5), (69, 7), (68, 7), (67, 6),
    (62, 6), (55, 6), (47, 6), (40, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (51, 5), (59, 5), (66, 5), (65, 7), (64, 7), (63, 7), (62, 7), (61, 6),
    (54, 6), (46, 6), (39, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(52, 5), (60, 5), (59, 7), (58, 7), (57, 7), (56, 7), (55, 7), (54, 7), (53, 6),
    (45, 6), (38, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(52, 7), (51, 7), (50, 7), (49, 7), (48, 7), (47, 7), (46, 7), (45, 7), (44, 6),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 05 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup05At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (43, 7), (42, 7), (41, 7), (40, 7), (39, 7), (38, 7), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup05At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (5, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup05At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (5, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup05At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (73, 4), (74, 4), (75, 4), (76, 4), (77, 4), (78, 4), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (79, 4), (80, 4),
    (81, 4), (82, 4), (83, 4), (84, 4), (85, 4), (86, 4), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (73, 5), (80, 5), (87, 4), (88, 4),
    (89, 4), (90, 4), (91, 4), (92, 4), (93, 4), (86, 6), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (74, 5), (81, 5), (88, 5), (94, 4), (95, 4),
    (96, 4), (97, 4), (98, 4), (92, 6), (85, 6), (78, 6), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (75, 5), (82, 5), (89, 5), (95, 5), (99, 4), (100, 4),
    (101, 4), (97, 6), (91, 6), (84, 6), (77, 6), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (76, 5), (83, 5), (90, 5), (96, 5), (100, 5), (102, 4),
    (100, 6), (96, 6), (90, 6), (83, 6), (76, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (77, 5), (84, 5), (91, 5), (97, 5), (101, 5), (100, 7), (99, 6),
    (95, 6), (89, 6), (82, 6), (75, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (78, 5), (85, 5), (92, 5), (98, 5), (97, 7), (96, 7), (95, 7), (94, 6),
    (88, 6), (81, 6), (74, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (86, 5), (93, 5), (92, 7), (91, 7), (90, 7), (89, 7), (88, 7), (87, 6),
    (80, 6), (73, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (86, 7), (85, 7), (84, 7), (83, 7), (82, 7), (81, 7), (80, 7), (79, 6),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 06 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup06At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (78, 7), (77, 7), (76, 7), (75, 7), (74, 7), (73, 7), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup06At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (6, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup06At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (6, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (103, 4), (104, 4), (105, 4), (106, 4), (107, 4), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (108, 4), (109, 4),
    (110, 4), (111, 4), (112, 4), (113, 4), (114, 4), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (103, 5), (109, 5), (115, 4),
    (116, 4), (117, 4), (118, 4), (119, 4), (120, 4), (114, 6), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (104, 5), (110, 5), (116, 5), (121, 4),
    (122, 4), (123, 4), (124, 4), (119, 6), (113, 6), (107, 6), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (105, 5), (111, 5), (117, 5), (122, 5), (125, 4),
    (126, 4), (123, 6), (118, 6), (112, 6), (106, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (106, 5), (112, 5), (118, 5), (123, 5), (126, 5), (125, 6),
    (122, 6), (117, 6), (111, 6), (105, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (107, 5), (113, 5), (119, 5), (124, 5), (123, 7), (122, 7), (121, 6),
    (116, 6), (110, 6), (104, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (114, 5), (120, 5), (119, 7), (118, 7), (117, 7), (116, 7), (115, 6),
    (109, 6), (103, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (114, 7), (113, 7), (112, 7), (111, 7), (110, 7), (109, 7), (108, 6),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 07 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup07At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (107, 7), (106, 7), (105, 7), (104, 7), (103, 7), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup07At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (7, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup07At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (7, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At00 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At00 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 0, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At01 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At01 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 1, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At02 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At02 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 2, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At03 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At03 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 3, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At04 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At04 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 4, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At05 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (127, 4),
    (128, 4), (129, 4), (130, 4), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At05 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 5, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At06 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (127, 5), (131, 4), (132, 4),
    (133, 4), (134, 4), (135, 4), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At06 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 6, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At07 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (128, 5), (132, 5), (136, 4),
    (137, 4), (138, 4), (134, 6), (130, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At07 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 7, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At08 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (129, 5), (133, 5), (137, 5), (139, 4),
    (137, 6), (133, 6), (129, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At08 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 8, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 09 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At09 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (130, 5), (134, 5), (138, 5), (137, 7), (136, 6),
    (132, 6), (128, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At09 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 9, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 10 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At10 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (135, 5), (134, 7), (133, 7), (132, 7), (131, 6),
    (127, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At10 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 10, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 11 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At11 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (130, 7), (129, 7), (128, 7), (127, 7), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At11 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 11, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup 08 12 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup08At12 : Fin 17 → (Fin 140 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborUpgradeLookup08At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (8, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup08At12 k).1))
            (oneOneThreeNeighborUpgradeMatrix (8, 12, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup08At12 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor upgrade lookup block 00 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock00 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup00At00, oneOneThreeNeighborUpgradeLookup00At01,
    oneOneThreeNeighborUpgradeLookup00At02, oneOneThreeNeighborUpgradeLookup00At03,
    oneOneThreeNeighborUpgradeLookup00At04, oneOneThreeNeighborUpgradeLookup00At05,
    oneOneThreeNeighborUpgradeLookup00At06, oneOneThreeNeighborUpgradeLookup00At07,
    oneOneThreeNeighborUpgradeLookup00At08, oneOneThreeNeighborUpgradeLookup00At09,
    oneOneThreeNeighborUpgradeLookup00At10, oneOneThreeNeighborUpgradeLookup00At11,
    oneOneThreeNeighborUpgradeLookup00At12]

/-- The one one three neighbor upgrade lookup block 01 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock01 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup01At00, oneOneThreeNeighborUpgradeLookup01At01,
    oneOneThreeNeighborUpgradeLookup01At02, oneOneThreeNeighborUpgradeLookup01At03,
    oneOneThreeNeighborUpgradeLookup01At04, oneOneThreeNeighborUpgradeLookup01At05,
    oneOneThreeNeighborUpgradeLookup01At06, oneOneThreeNeighborUpgradeLookup01At07,
    oneOneThreeNeighborUpgradeLookup01At08, oneOneThreeNeighborUpgradeLookup01At09,
    oneOneThreeNeighborUpgradeLookup01At10, oneOneThreeNeighborUpgradeLookup01At11,
    oneOneThreeNeighborUpgradeLookup01At12]

/-- The one one three neighbor upgrade lookup block 02 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock02 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup02At00, oneOneThreeNeighborUpgradeLookup02At01,
    oneOneThreeNeighborUpgradeLookup02At02, oneOneThreeNeighborUpgradeLookup02At03,
    oneOneThreeNeighborUpgradeLookup02At04, oneOneThreeNeighborUpgradeLookup02At05,
    oneOneThreeNeighborUpgradeLookup02At06, oneOneThreeNeighborUpgradeLookup02At07,
    oneOneThreeNeighborUpgradeLookup02At08, oneOneThreeNeighborUpgradeLookup02At09,
    oneOneThreeNeighborUpgradeLookup02At10, oneOneThreeNeighborUpgradeLookup02At11,
    oneOneThreeNeighborUpgradeLookup02At12]

/-- The one one three neighbor upgrade lookup block 03 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock03 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup03At00, oneOneThreeNeighborUpgradeLookup03At01,
    oneOneThreeNeighborUpgradeLookup03At02, oneOneThreeNeighborUpgradeLookup03At03,
    oneOneThreeNeighborUpgradeLookup03At04, oneOneThreeNeighborUpgradeLookup03At05,
    oneOneThreeNeighborUpgradeLookup03At06, oneOneThreeNeighborUpgradeLookup03At07,
    oneOneThreeNeighborUpgradeLookup03At08, oneOneThreeNeighborUpgradeLookup03At09,
    oneOneThreeNeighborUpgradeLookup03At10, oneOneThreeNeighborUpgradeLookup03At11,
    oneOneThreeNeighborUpgradeLookup03At12]

/-- The one one three neighbor upgrade lookup block 04 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock04 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup04At00, oneOneThreeNeighborUpgradeLookup04At01,
    oneOneThreeNeighborUpgradeLookup04At02, oneOneThreeNeighborUpgradeLookup04At03,
    oneOneThreeNeighborUpgradeLookup04At04, oneOneThreeNeighborUpgradeLookup04At05,
    oneOneThreeNeighborUpgradeLookup04At06, oneOneThreeNeighborUpgradeLookup04At07,
    oneOneThreeNeighborUpgradeLookup04At08, oneOneThreeNeighborUpgradeLookup04At09,
    oneOneThreeNeighborUpgradeLookup04At10, oneOneThreeNeighborUpgradeLookup04At11,
    oneOneThreeNeighborUpgradeLookup04At12]

/-- The one one three neighbor upgrade lookup block 05 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock05 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup05At00, oneOneThreeNeighborUpgradeLookup05At01,
    oneOneThreeNeighborUpgradeLookup05At02, oneOneThreeNeighborUpgradeLookup05At03,
    oneOneThreeNeighborUpgradeLookup05At04, oneOneThreeNeighborUpgradeLookup05At05,
    oneOneThreeNeighborUpgradeLookup05At06, oneOneThreeNeighborUpgradeLookup05At07,
    oneOneThreeNeighborUpgradeLookup05At08, oneOneThreeNeighborUpgradeLookup05At09,
    oneOneThreeNeighborUpgradeLookup05At10, oneOneThreeNeighborUpgradeLookup05At11,
    oneOneThreeNeighborUpgradeLookup05At12]

/-- The one one three neighbor upgrade lookup block 06 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock06 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup06At00, oneOneThreeNeighborUpgradeLookup06At01,
    oneOneThreeNeighborUpgradeLookup06At02, oneOneThreeNeighborUpgradeLookup06At03,
    oneOneThreeNeighborUpgradeLookup06At04, oneOneThreeNeighborUpgradeLookup06At05,
    oneOneThreeNeighborUpgradeLookup06At06, oneOneThreeNeighborUpgradeLookup06At07,
    oneOneThreeNeighborUpgradeLookup06At08, oneOneThreeNeighborUpgradeLookup06At09,
    oneOneThreeNeighborUpgradeLookup06At10, oneOneThreeNeighborUpgradeLookup06At11,
    oneOneThreeNeighborUpgradeLookup06At12]

/-- The one one three neighbor upgrade lookup block 07 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock07 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup07At00, oneOneThreeNeighborUpgradeLookup07At01,
    oneOneThreeNeighborUpgradeLookup07At02, oneOneThreeNeighborUpgradeLookup07At03,
    oneOneThreeNeighborUpgradeLookup07At04, oneOneThreeNeighborUpgradeLookup07At05,
    oneOneThreeNeighborUpgradeLookup07At06, oneOneThreeNeighborUpgradeLookup07At07,
    oneOneThreeNeighborUpgradeLookup07At08, oneOneThreeNeighborUpgradeLookup07At09,
    oneOneThreeNeighborUpgradeLookup07At10, oneOneThreeNeighborUpgradeLookup07At11,
    oneOneThreeNeighborUpgradeLookup07At12]

/-- The one one three neighbor upgrade lookup block 08 table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookupBlock08 : Fin 13 → (Fin 17 → (Fin 140 × Fin 8)) :=
  ![oneOneThreeNeighborUpgradeLookup08At00, oneOneThreeNeighborUpgradeLookup08At01,
    oneOneThreeNeighborUpgradeLookup08At02, oneOneThreeNeighborUpgradeLookup08At03,
    oneOneThreeNeighborUpgradeLookup08At04, oneOneThreeNeighborUpgradeLookup08At05,
    oneOneThreeNeighborUpgradeLookup08At06, oneOneThreeNeighborUpgradeLookup08At07,
    oneOneThreeNeighborUpgradeLookup08At08, oneOneThreeNeighborUpgradeLookup08At09,
    oneOneThreeNeighborUpgradeLookup08At10, oneOneThreeNeighborUpgradeLookup08At11,
    oneOneThreeNeighborUpgradeLookup08At12]

/-- The one one three neighbor upgrade lookup table for finite certificate replay. -/
def oneOneThreeNeighborUpgradeLookup : Fin 9 → Fin 13 → Fin 17 → (Fin 140 × Fin 8) :=
  ![oneOneThreeNeighborUpgradeLookupBlock00, oneOneThreeNeighborUpgradeLookupBlock01,
    oneOneThreeNeighborUpgradeLookupBlock02, oneOneThreeNeighborUpgradeLookupBlock03,
    oneOneThreeNeighborUpgradeLookupBlock04, oneOneThreeNeighborUpgradeLookupBlock05,
    oneOneThreeNeighborUpgradeLookupBlock06, oneOneThreeNeighborUpgradeLookupBlock07,
    oneOneThreeNeighborUpgradeLookupBlock08]

theorem oneOneThreeNeighborUpgradeLookup_checked (i : Fin 9) (j : Fin 13) :
    ∀ k : Fin 17,
      OneOneThreeNeighborUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborUpgradeMatrix
              (oneOneThreeNeighborUpgradeRepresentativeCodes
                (oneOneThreeNeighborUpgradeLookup i j k).1))
            (oneOneThreeNeighborUpgradeMatrix (i, j, k))
            (oneOneThreeNeighborUpgradeAutomorphisms
              (oneOneThreeNeighborUpgradeLookup i j k).2) =
          true :=
  by
  fin_cases i
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup00At00_checked
    · exact oneOneThreeNeighborUpgradeLookup00At01_checked
    · exact oneOneThreeNeighborUpgradeLookup00At02_checked
    · exact oneOneThreeNeighborUpgradeLookup00At03_checked
    · exact oneOneThreeNeighborUpgradeLookup00At04_checked
    · exact oneOneThreeNeighborUpgradeLookup00At05_checked
    · exact oneOneThreeNeighborUpgradeLookup00At06_checked
    · exact oneOneThreeNeighborUpgradeLookup00At07_checked
    · exact oneOneThreeNeighborUpgradeLookup00At08_checked
    · exact oneOneThreeNeighborUpgradeLookup00At09_checked
    · exact oneOneThreeNeighborUpgradeLookup00At10_checked
    · exact oneOneThreeNeighborUpgradeLookup00At11_checked
    · exact oneOneThreeNeighborUpgradeLookup00At12_checked
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup01At00_checked
    · exact oneOneThreeNeighborUpgradeLookup01At01_checked
    · exact oneOneThreeNeighborUpgradeLookup01At02_checked
    · exact oneOneThreeNeighborUpgradeLookup01At03_checked
    · exact oneOneThreeNeighborUpgradeLookup01At04_checked
    · exact oneOneThreeNeighborUpgradeLookup01At05_checked
    · exact oneOneThreeNeighborUpgradeLookup01At06_checked
    · exact oneOneThreeNeighborUpgradeLookup01At07_checked
    · exact oneOneThreeNeighborUpgradeLookup01At08_checked
    · exact oneOneThreeNeighborUpgradeLookup01At09_checked
    · exact oneOneThreeNeighborUpgradeLookup01At10_checked
    · exact oneOneThreeNeighborUpgradeLookup01At11_checked
    · exact oneOneThreeNeighborUpgradeLookup01At12_checked
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup02At00_checked
    · exact oneOneThreeNeighborUpgradeLookup02At01_checked
    · exact oneOneThreeNeighborUpgradeLookup02At02_checked
    · exact oneOneThreeNeighborUpgradeLookup02At03_checked
    · exact oneOneThreeNeighborUpgradeLookup02At04_checked
    · exact oneOneThreeNeighborUpgradeLookup02At05_checked
    · exact oneOneThreeNeighborUpgradeLookup02At06_checked
    · exact oneOneThreeNeighborUpgradeLookup02At07_checked
    · exact oneOneThreeNeighborUpgradeLookup02At08_checked
    · exact oneOneThreeNeighborUpgradeLookup02At09_checked
    · exact oneOneThreeNeighborUpgradeLookup02At10_checked
    · exact oneOneThreeNeighborUpgradeLookup02At11_checked
    · exact oneOneThreeNeighborUpgradeLookup02At12_checked
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup03At00_checked
    · exact oneOneThreeNeighborUpgradeLookup03At01_checked
    · exact oneOneThreeNeighborUpgradeLookup03At02_checked
    · exact oneOneThreeNeighborUpgradeLookup03At03_checked
    · exact oneOneThreeNeighborUpgradeLookup03At04_checked
    · exact oneOneThreeNeighborUpgradeLookup03At05_checked
    · exact oneOneThreeNeighborUpgradeLookup03At06_checked
    · exact oneOneThreeNeighborUpgradeLookup03At07_checked
    · exact oneOneThreeNeighborUpgradeLookup03At08_checked
    · exact oneOneThreeNeighborUpgradeLookup03At09_checked
    · exact oneOneThreeNeighborUpgradeLookup03At10_checked
    · exact oneOneThreeNeighborUpgradeLookup03At11_checked
    · exact oneOneThreeNeighborUpgradeLookup03At12_checked
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup04At00_checked
    · exact oneOneThreeNeighborUpgradeLookup04At01_checked
    · exact oneOneThreeNeighborUpgradeLookup04At02_checked
    · exact oneOneThreeNeighborUpgradeLookup04At03_checked
    · exact oneOneThreeNeighborUpgradeLookup04At04_checked
    · exact oneOneThreeNeighborUpgradeLookup04At05_checked
    · exact oneOneThreeNeighborUpgradeLookup04At06_checked
    · exact oneOneThreeNeighborUpgradeLookup04At07_checked
    · exact oneOneThreeNeighborUpgradeLookup04At08_checked
    · exact oneOneThreeNeighborUpgradeLookup04At09_checked
    · exact oneOneThreeNeighborUpgradeLookup04At10_checked
    · exact oneOneThreeNeighborUpgradeLookup04At11_checked
    · exact oneOneThreeNeighborUpgradeLookup04At12_checked
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup05At00_checked
    · exact oneOneThreeNeighborUpgradeLookup05At01_checked
    · exact oneOneThreeNeighborUpgradeLookup05At02_checked
    · exact oneOneThreeNeighborUpgradeLookup05At03_checked
    · exact oneOneThreeNeighborUpgradeLookup05At04_checked
    · exact oneOneThreeNeighborUpgradeLookup05At05_checked
    · exact oneOneThreeNeighborUpgradeLookup05At06_checked
    · exact oneOneThreeNeighborUpgradeLookup05At07_checked
    · exact oneOneThreeNeighborUpgradeLookup05At08_checked
    · exact oneOneThreeNeighborUpgradeLookup05At09_checked
    · exact oneOneThreeNeighborUpgradeLookup05At10_checked
    · exact oneOneThreeNeighborUpgradeLookup05At11_checked
    · exact oneOneThreeNeighborUpgradeLookup05At12_checked
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup06At00_checked
    · exact oneOneThreeNeighborUpgradeLookup06At01_checked
    · exact oneOneThreeNeighborUpgradeLookup06At02_checked
    · exact oneOneThreeNeighborUpgradeLookup06At03_checked
    · exact oneOneThreeNeighborUpgradeLookup06At04_checked
    · exact oneOneThreeNeighborUpgradeLookup06At05_checked
    · exact oneOneThreeNeighborUpgradeLookup06At06_checked
    · exact oneOneThreeNeighborUpgradeLookup06At07_checked
    · exact oneOneThreeNeighborUpgradeLookup06At08_checked
    · exact oneOneThreeNeighborUpgradeLookup06At09_checked
    · exact oneOneThreeNeighborUpgradeLookup06At10_checked
    · exact oneOneThreeNeighborUpgradeLookup06At11_checked
    · exact oneOneThreeNeighborUpgradeLookup06At12_checked
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup07At00_checked
    · exact oneOneThreeNeighborUpgradeLookup07At01_checked
    · exact oneOneThreeNeighborUpgradeLookup07At02_checked
    · exact oneOneThreeNeighborUpgradeLookup07At03_checked
    · exact oneOneThreeNeighborUpgradeLookup07At04_checked
    · exact oneOneThreeNeighborUpgradeLookup07At05_checked
    · exact oneOneThreeNeighborUpgradeLookup07At06_checked
    · exact oneOneThreeNeighborUpgradeLookup07At07_checked
    · exact oneOneThreeNeighborUpgradeLookup07At08_checked
    · exact oneOneThreeNeighborUpgradeLookup07At09_checked
    · exact oneOneThreeNeighborUpgradeLookup07At10_checked
    · exact oneOneThreeNeighborUpgradeLookup07At11_checked
    · exact oneOneThreeNeighborUpgradeLookup07At12_checked
  · fin_cases j
    · exact oneOneThreeNeighborUpgradeLookup08At00_checked
    · exact oneOneThreeNeighborUpgradeLookup08At01_checked
    · exact oneOneThreeNeighborUpgradeLookup08At02_checked
    · exact oneOneThreeNeighborUpgradeLookup08At03_checked
    · exact oneOneThreeNeighborUpgradeLookup08At04_checked
    · exact oneOneThreeNeighborUpgradeLookup08At05_checked
    · exact oneOneThreeNeighborUpgradeLookup08At06_checked
    · exact oneOneThreeNeighborUpgradeLookup08At07_checked
    · exact oneOneThreeNeighborUpgradeLookup08At08_checked
    · exact oneOneThreeNeighborUpgradeLookup08At09_checked
    · exact oneOneThreeNeighborUpgradeLookup08At10_checked
    · exact oneOneThreeNeighborUpgradeLookup08At11_checked
    · exact oneOneThreeNeighborUpgradeLookup08At12_checked

/-- All positive truant-six upgrades of the neighbor are universal. -/
theorem oneOneThreeNeighborUpgrade_universal (c : OneOneThreeNeighborUpgradeCode)
    (hc : OneOneThreeNeighborUpgradeValid c) :
    Universal (oneOneThreeNeighborUpgradeForm c) :=
  by
  have h := oneOneThreeNeighborUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  exact
    (matrixChangeOfBasisCheck_universal_iff h).mpr
      (oneOneThreeNeighborUpgradeRepresentative_universal
        (oneOneThreeNeighborUpgradeLookup c.1 c.2.1 c.2.2).1)

end Freely290
