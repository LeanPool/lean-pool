/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinaryD221PairCore
public import LeanPool.Freely290.SplitPrimeSingleModulus

/-! # Candidate 28 ordinary d9 small orbits core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

/-- The candidate 28 ordinary d 9 small orbits good data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD9SmallOrbitsGood : List ℤ :=
  [0, 1, 4, 7]

/-- The candidate 28 ordinary d 9 small orbits size data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD9SmallOrbitsSize : Fin 3 → ℕ :=
  ![1, 1, 4]

/-- The candidate 28 ordinary d 9 small orbits f 0 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD9SmallOrbitsF0 : GroupedCosetFrames 1 :=
  ![![![9, -9, -54], ![0, -27, 9], ![18, 0, 0]]]

/-- The candidate 28 ordinary d 9 small orbits f 1 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD9SmallOrbitsF1 : GroupedCosetFrames 1 :=
  ![![![27, -27, -18], ![-9, -18, 27], ![-9, -9, -18]]]

/-- The candidate 28 ordinary d 9 small orbits f 2 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD9SmallOrbitsF2 : GroupedCosetFrames 4 :=
  ![![![6, -36, 24], ![-12, 9, 33], ![-15, -9, -6]],
    ![![9, 33, 30], ![-27, 6, 3], ![0, -6, 24]],
    ![![18, 12, 48], ![-18, -15, 21], ![-9, 15, 6]],
    ![![1, 39, 14], ![-11, -6, 35], ![-16, 6, -8]]]

/-- The indexed forms or coordinate frames used in candidate 28 ordinary d 9 small orbits frames.
-/
def candidate28OrdinaryD9SmallOrbitsFrames :
    (i : Fin 3) → GroupedCosetFrames (candidate28OrdinaryD9SmallOrbitsSize i) :=
  (Fin.cases candidate28OrdinaryD9SmallOrbitsF0
    (Fin.cases candidate28OrdinaryD9SmallOrbitsF1
      (Fin.cases candidate28OrdinaryD9SmallOrbitsF2 (fun t ↦ Fin.elim0 t))))

theorem candidate28OrdinaryD9SmallOrbitsGram :
    ∀ l j,
      scaledMatrixTransferCheck ((19 : ℤ) • candidate28FullSeedMatrix)
          splitPrimeOrdinaryMatrix (candidate28OrdinaryD9SmallOrbitsFrames l j) 171 =
        true :=
  by decide +kernel

theorem candidate28OrdinaryD9SmallOrbitsIsotropic :
    ∀ r,
      (19 : ℤ) ∣ splitPrimeNorm (splitPrimeChartVector r) →
        ∀ j,
          residueDivisibilityCheck
              (candidate28OrdinaryD9SmallOrbitsFrames (candidate28OrdinaryD221Orbit r).1
                  j *
                candidate28OrdinaryD221Signs (candidate28OrdinaryD221Orbit r).2)
              19 (splitPrimeChartVector r) =
            true :=
  by decide +kernel

end Freely290
