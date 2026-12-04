/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinaryD221PairCore
public import LeanPool.Freely290.SplitPrimeSingleModulus

/-! # Candidate 28 ordinary d33 small orbits core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

/-- The candidate 28 ordinary d 33 small orbits good data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD33SmallOrbitsGood : List ℤ :=
  [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]

/-- The candidate 28 ordinary d 33 small orbits size data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD33SmallOrbitsSize : Fin 3 → ℕ :=
  ![1, 1, 15]

/-- The candidate 28 ordinary d 33 small orbits f 0 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD33SmallOrbitsF0 : GroupedCosetFrames 1 :=
  ![![![33, -33, -198], ![0, -99, 33], ![66, 0, 0]]]

/-- The candidate 28 ordinary d 33 small orbits f 1 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD33SmallOrbitsF1 : GroupedCosetFrames 1 :=
  ![![![99, -99, -66], ![-33, -66, 99], ![-33, -33, -66]]]

/-- The candidate 28 ordinary d 33 small orbits f 2 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD33SmallOrbitsF2 : GroupedCosetFrames 15 :=
  ![![![22, -132, 88], ![-44, 33, 121], ![-55, -33, -22]],
    ![![33, 121, 110], ![-99, 22, 11], ![0, -22, 88]],
    ![![66, 44, 176], ![-66, -55, 77], ![-33, 55, 22]],
    ![![92, -42, -152], ![-5, -96, 47], ![-41, -15, -70]],
    ![![87, 33, -162], ![-18, 99, 21], ![-42, 0, -72]],
    ![![103, -33, -142], ![-20, -99, 17], ![-34, 0, -80]],
    ![![99, 27, -150], ![-33, 96, -9], ![-33, -15, -78]],
    ![![121, 39, -106], ![-22, -69, -101], ![-22, 48, -56]],
    ![![116, 54, -104], ![-31, -48, -119], ![-23, 57, -34]],
    ![![81, 9, -174], ![-60, -69, -63], ![-30, 48, -48]],
    ![![126, -36, -96], ![-30, 51, -117], ![-15, -57, -42]],
    ![![83, -21, -170], ![-68, 51, -79], ![-23, -57, -34]],
    ![![123, -51, -90], ![-36, 27, -129], ![-15, -63, -18]],
    ![![94, -12, -160], ![-74, 27, -91], ![-7, -63, -26]],
    ![![93, 3, -162], ![-69, -48, -81], ![-15, 57, -42]]]

/-- The indexed forms or coordinate frames used in candidate 28 ordinary d 33 small orbits frames.
-/
def candidate28OrdinaryD33SmallOrbitsFrames :
    (i : Fin 3) → GroupedCosetFrames (candidate28OrdinaryD33SmallOrbitsSize i) :=
  (Fin.cases candidate28OrdinaryD33SmallOrbitsF0
    (Fin.cases candidate28OrdinaryD33SmallOrbitsF1
      (Fin.cases candidate28OrdinaryD33SmallOrbitsF2 (fun t ↦ Fin.elim0 t))))

theorem candidate28OrdinaryD33SmallOrbitsGram :
    ∀ l j,
      scaledMatrixTransferCheck ((19 : ℤ) • candidate28FullSeedMatrix)
          splitPrimeOrdinaryMatrix (candidate28OrdinaryD33SmallOrbitsFrames l j) 627 =
        true :=
  by decide +kernel

theorem candidate28OrdinaryD33SmallOrbitsIsotropic :
    ∀ r,
      (19 : ℤ) ∣ splitPrimeNorm (splitPrimeChartVector r) →
        ∀ j,
          residueDivisibilityCheck
              (candidate28OrdinaryD33SmallOrbitsFrames (candidate28OrdinaryD221Orbit r).1
                  j *
                candidate28OrdinaryD221Signs (candidate28OrdinaryD221Orbit r).2)
              19 (splitPrimeChartVector r) =
            true :=
  by decide +kernel

end Freely290
