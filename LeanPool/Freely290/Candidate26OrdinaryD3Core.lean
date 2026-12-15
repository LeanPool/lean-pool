/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeOrdinary
public import LeanPool.Freely290.Candidate26FullUpgradeCore

/-! # Candidate 26 ordinary d3 core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The coordinate frames for line 0. -/
def candidate26OrdinaryD3FramesRows00 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![9, -3, -12], ![-6, -3, -9], ![0, -6, 0]],
    ![![9, -3, -12], ![-6, -3, -9], ![0, -6, 0]],
    ![![9, -3, -12], ![-6, -3, -9], ![0, -6, 0]],
    ![![9, -3, -12], ![-6, -3, -9], ![0, -6, 0]]]

/-- The coordinate frames for line 1. -/
def candidate26OrdinaryD3FramesRows01 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![9, -3, 12], ![-6, -3, 9], ![0, -6, 0]],
    ![![9, -3, 12], ![-6, -3, 9], ![0, -6, 0]],
    ![![9, -3, 12], ![-6, -3, 9], ![0, -6, 0]],
    ![![9, -3, 12], ![-6, -3, 9], ![0, -6, 0]]]

/-- The coordinate frames for line 2. -/
def candidate26OrdinaryD3FramesRows02 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![4, -12, 2], ![-1, 0, 13], ![-5, -3, 2]],
    ![![9, -9, 0], ![0, -1, 13], ![-3, -5, 2]],
    ![![7, -9, -8], ![5, 6, -7], ![-2, 0, -8]],
    ![![9, -7, 8], ![-6, -5, 7], ![0, 2, 8]]]

/-- The coordinate frames for line 3. -/
def candidate26OrdinaryD3FramesRows03 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![4, -12, -2], ![-1, 0, -13], ![-5, -3, -2]],
    ![![9, -9, 0], ![0, -1, -13], ![-3, -5, -2]],
    ![![7, -9, 8], ![5, 6, 7], ![-2, 0, 8]],
    ![![9, -7, -8], ![-6, -5, -7], ![0, 2, -8]]]

/-- The coordinate frames for line 4. -/
def candidate26OrdinaryD3FramesRows04 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, 0, -18], ![2, -9, -1], ![-5, -3, -2]],
    ![![0, 0, 18], ![2, -9, 1], ![-5, -3, 2]],
    ![![0, 0, -18], ![6, 7, -1], ![-3, 5, -2]],
    ![![0, 0, 18], ![6, 7, 1], ![-3, 5, 2]]]

/-- The coordinate frames for line 5. -/
def candidate26OrdinaryD3FramesRows05 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![9, 3, -12], ![0, 9, 3], ![-3, 3, -6]],
    ![![9, 3, -12], ![0, 9, 3], ![-3, 3, -6]],
    ![![9, 3, -12], ![0, 9, 3], ![-3, 3, -6]],
    ![![9, 3, -12], ![0, 9, 3], ![-3, 3, -6]]]

/-- The coordinate frames for line 6. -/
def candidate26OrdinaryD3FramesRows06 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![9, 3, 12], ![0, 9, -3], ![-3, 3, 6]],
    ![![9, 3, 12], ![0, 9, -3], ![-3, 3, 6]],
    ![![9, 3, 12], ![0, 9, -3], ![-3, 3, 6]],
    ![![9, 3, 12], ![0, 9, -3], ![-3, 3, 6]]]

/-- The coordinate frames for line 7. -/
def candidate26OrdinaryD3FramesRows07 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, 12, 6], ![6, 3, -9], ![-3, 3, -6]],
    ![![0, 12, 6], ![6, 3, -9], ![-3, 3, -6]],
    ![![0, 12, 6], ![6, 3, -9], ![-3, 3, -6]],
    ![![0, 12, 6], ![6, 3, -9], ![-3, 3, -6]]]

/-- The coordinate frames for line 8. -/
def candidate26OrdinaryD3FramesRows08 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, 12, -6], ![6, 3, 9], ![-3, 3, 6]],
    ![![0, 12, -6], ![6, 3, 9], ![-3, 3, 6]],
    ![![0, 12, -6], ![6, 3, 9], ![-3, 3, 6]],
    ![![0, 12, -6], ![6, 3, 9], ![-3, 3, 6]]]

/-- The coordinate frames for line 9. -/
def candidate26OrdinaryD3FramesRows09 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, -12, 6], ![6, -3, -9], ![-3, -3, -6]],
    ![![0, -12, 6], ![6, -3, -9], ![-3, -3, -6]],
    ![![0, -12, 6], ![6, -3, -9], ![-3, -3, -6]],
    ![![0, -12, 6], ![6, -3, -9], ![-3, -3, -6]]]

/-- The coordinate frames for line 10. -/
def candidate26OrdinaryD3FramesRows10 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, -12, -6], ![6, -3, 9], ![-3, -3, 6]],
    ![![0, -12, -6], ![6, -3, 9], ![-3, -3, 6]],
    ![![0, -12, -6], ![6, -3, 9], ![-3, -3, 6]],
    ![![0, -12, -6], ![6, -3, 9], ![-3, -3, 6]]]

/-- The coordinate frames for line 11. -/
def candidate26OrdinaryD3FramesRows11 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![9, -3, -12], ![0, -9, 3], ![-3, -3, -6]],
    ![![9, -3, -12], ![0, -9, 3], ![-3, -3, -6]],
    ![![9, -3, -12], ![0, -9, 3], ![-3, -3, -6]],
    ![![9, -3, -12], ![0, -9, 3], ![-3, -3, -6]]]

/-- The coordinate frames for line 12. -/
def candidate26OrdinaryD3FramesRows12 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![9, -3, 12], ![0, -9, -3], ![-3, -3, 6]],
    ![![9, -3, 12], ![0, -9, -3], ![-3, -3, 6]],
    ![![9, -3, 12], ![0, -9, -3], ![-3, -3, 6]],
    ![![9, -3, 12], ![0, -9, -3], ![-3, -3, 6]]]

/-- The coordinate frames for line 13. -/
def candidate26OrdinaryD3FramesRows13 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, 0, -18], ![2, 9, -1], ![-5, 3, -2]],
    ![![0, 0, 18], ![2, 9, 1], ![-5, 3, 2]],
    ![![0, 0, -18], ![6, -7, -1], ![-3, -5, -2]],
    ![![0, 0, 18], ![6, -7, 1], ![-3, -5, 2]]]

/-- The coordinate frames for line 14. -/
def candidate26OrdinaryD3FramesRows14 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![4, 12, 2], ![-1, 0, 13], ![-5, 3, 2]],
    ![![9, 9, 0], ![0, 1, 13], ![-3, 5, 2]],
    ![![7, 9, -8], ![5, -6, -7], ![-2, 0, -8]],
    ![![9, 7, 8], ![-6, 5, 7], ![0, -2, 8]]]

/-- The coordinate frames for line 15. -/
def candidate26OrdinaryD3FramesRows15 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![4, 12, -2], ![-1, 0, -13], ![-5, 3, -2]],
    ![![9, 9, 0], ![0, 1, -13], ![-3, 5, -2]],
    ![![7, 9, 8], ![5, -6, 7], ![-2, 0, 8]],
    ![![9, 7, -8], ![-6, 5, -7], ![0, -2, -8]]]

/-- The coordinate frames for line 16. -/
def candidate26OrdinaryD3FramesRows16 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![3, -9, 12], ![3, -6, -9], ![6, 0, 0]],
    ![![3, -9, 12], ![3, -6, -9], ![6, 0, 0]],
    ![![3, -9, 12], ![3, -6, -9], ![6, 0, 0]],
    ![![3, -9, 12], ![3, -6, -9], ![6, 0, 0]]]

/-- The coordinate frames for line 17. -/
def candidate26OrdinaryD3FramesRows17 : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![3, -9, -12], ![3, -6, 9], ![6, 0, 0]],
    ![![3, -9, -12], ![3, -6, 9], ![6, 0, 0]],
    ![![3, -9, -12], ![3, -6, 9], ![6, 0, 0]],
    ![![3, -9, -12], ![3, -6, 9], ![6, 0, 0]]]

/-- Coordinate frames for lines 0 through 2. -/
def candidate26OrdinaryD3FramesGroup0 : Fin 3 → Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD3FramesRows00, candidate26OrdinaryD3FramesRows01,
    candidate26OrdinaryD3FramesRows02]

/-- Coordinate frames for lines 3 through 5. -/
def candidate26OrdinaryD3FramesGroup1 : Fin 3 → Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD3FramesRows03, candidate26OrdinaryD3FramesRows04,
    candidate26OrdinaryD3FramesRows05]

/-- Coordinate frames for lines 6 through 8. -/
def candidate26OrdinaryD3FramesGroup2 : Fin 3 → Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD3FramesRows06, candidate26OrdinaryD3FramesRows07,
    candidate26OrdinaryD3FramesRows08]

/-- Coordinate frames for lines 9 through 11. -/
def candidate26OrdinaryD3FramesGroup3 : Fin 3 → Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD3FramesRows09, candidate26OrdinaryD3FramesRows10,
    candidate26OrdinaryD3FramesRows11]

/-- Coordinate frames for lines 12 through 14. -/
def candidate26OrdinaryD3FramesGroup4 : Fin 3 → Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD3FramesRows12, candidate26OrdinaryD3FramesRows13,
    candidate26OrdinaryD3FramesRows14]

/-- Coordinate frames for lines 15 through 17. -/
def candidate26OrdinaryD3FramesGroup5 : Fin 3 → Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD3FramesRows15, candidate26OrdinaryD3FramesRows16,
    candidate26OrdinaryD3FramesRows17]

/-- The indexed forms or coordinate frames used in candidate 26 ordinary d 3 frames. -/
def candidate26OrdinaryD3Frames (l : Fin 18) (j : Fin 4) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      candidate26OrdinaryD3FramesGroup0
      (Fin.append
        candidate26OrdinaryD3FramesGroup1
        candidate26OrdinaryD3FramesGroup2))
    (Fin.append
      candidate26OrdinaryD3FramesGroup3
      (Fin.append
        candidate26OrdinaryD3FramesGroup4
        candidate26OrdinaryD3FramesGroup5))) l j

/-- The candidate 26 ordinary d 3 line data used in the quadratic-form certificates. -/
def candidate26OrdinaryD3Line (r : SplitPrimeChart 17) : Fin 18 :=
  match r with
  | .inl (y, z) =>
    match y.val with
    | 0 => if z.val = 5 then 0 else if z.val = 12 then 1 else 0
    | 1 => if z.val = 4 then 2 else if z.val = 13 then 3 else 0
    | 4 => if z.val = 0 then 4 else 0
    | 5 => if z.val = 2 then 5 else if z.val = 15 then 6 else 0
    | 7 => if z.val = 3 then 7 else if z.val = 14 then 8 else 0
    | 10 => if z.val = 3 then 9 else if z.val = 14 then 10 else 0
    | 12 => if z.val = 2 then 11 else if z.val = 15 then 12 else 0
    | 13 => if z.val = 0 then 13 else 0
    | 16 => if z.val = 4 then 14 else if z.val = 13 then 15 else 0
    | _ => 0
  | .inr (.inl z) => if z.val = 5 then 16 else if z.val = 12 then 17 else 0
  | .inr (.inr _) => 0

theorem candidate26OrdinaryD3Matrices :
    ∀ l j,
      scaledMatrixTransferCheck ((17 : ℤ) • candidate26FullSeedMatrix)
          splitPrimeOrdinaryMatrix (candidate26OrdinaryD3Frames l j) 51 =
        true :=
  by decide +kernel

theorem candidate26OrdinaryD3Isotropic :
    ∀ r,
      (17 : ℤ) ∣ splitPrimeNorm (splitPrimeChartVector r) →
        ∀ j,
          residueDivisibilityCheck
              (candidate26OrdinaryD3Frames (candidate26OrdinaryD3Line r) j) 17
              (splitPrimeChartVector r) =
            true :=
  by decide +kernel

end Freely290
