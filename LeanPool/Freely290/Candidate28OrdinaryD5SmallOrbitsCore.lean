/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinaryD221PairCore
public import LeanPool.Freely290.SplitPrimeSingleModulus

/-! # Candidate 28 ordinary d5 small orbits core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

/-- The candidate 28 ordinary d 5 small orbits good data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD5SmallOrbitsGood : List ℤ :=
  [0, 2, 3]

/-- The candidate 28 ordinary d 5 small orbits size data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD5SmallOrbitsSize : Fin 3 → ℕ :=
  ![1, 1, 6]

/-- The candidate 28 ordinary d 5 small orbits f 0 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD5SmallOrbitsF0 : GroupedCosetFrames 1 :=
  ![![![5, -5, -30], ![0, -15, 5], ![10, 0, 0]]]

/-- The candidate 28 ordinary d 5 small orbits f 1 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD5SmallOrbitsF1 : GroupedCosetFrames 1 :=
  ![![![15, -15, -10], ![-5, -10, 15], ![-5, -5, -10]]]

/-- The candidate 28 ordinary d 5 small orbits f 2 data used in the quadratic-form certificates.
-/
def candidate28OrdinaryD5SmallOrbitsF2 : GroupedCosetFrames 6 :=
  ![![![4, -14, -24], ![-3, -12, 13], ![-9, -1, -6]],
    ![![1, -7, -30], ![-12, 9, -5], ![-6, -8, 0]],
    ![![12, 18, -8], ![-1, -4, -21], ![-7, 7, -2]],
    ![![7, 17, -18], ![-14, 1, -9], ![-2, 8, 8]],
    ![![21, -3, 10], ![-2, 11, 15], ![-1, -7, 10]],
    ![![18, -12, -8], ![-8, -13, 3], ![-1, -1, -14]]]

/-- The indexed forms or coordinate frames used in candidate 28 ordinary d 5 small orbits frames.
-/
def candidate28OrdinaryD5SmallOrbitsFrames :
    (i : Fin 3) → GroupedCosetFrames (candidate28OrdinaryD5SmallOrbitsSize i) :=
  (Fin.cases candidate28OrdinaryD5SmallOrbitsF0
    (Fin.cases candidate28OrdinaryD5SmallOrbitsF1
      (Fin.cases candidate28OrdinaryD5SmallOrbitsF2 (fun t ↦ Fin.elim0 t))))

theorem candidate28OrdinaryD5SmallOrbitsGram :
    ∀ l j,
      scaledMatrixTransferCheck ((19 : ℤ) • candidate28FullSeedMatrix)
          splitPrimeOrdinaryMatrix (candidate28OrdinaryD5SmallOrbitsFrames l j) 95 =
        true :=
  by decide +kernel

theorem candidate28OrdinaryD5SmallOrbitsIsotropic :
    ∀ r,
      (19 : ℤ) ∣ splitPrimeNorm (splitPrimeChartVector r) →
        ∀ j,
          residueDivisibilityCheck
              (candidate28OrdinaryD5SmallOrbitsFrames (candidate28OrdinaryD221Orbit r).1
                  j *
                candidate28OrdinaryD221Signs (candidate28OrdinaryD221Orbit r).2)
              19 (splitPrimeChartVector r) =
            true :=
  by decide +kernel

end Freely290
