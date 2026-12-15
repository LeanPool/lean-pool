/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeOrdinary
public import LeanPool.Freely290.Candidate26FullUpgradeCore

/-! # Candidate 26 ordinary d7 core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The coordinate frames for line 0. -/
def candidate26OrdinaryD7FramesRows00 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![21, -7, -28], ![-14, -7, -21], ![0, -14, 0]],
    ![![21, -7, -28], ![-14, -7, -21], ![0, -14, 0]],
    ![![21, -7, -28], ![-14, -7, -21], ![0, -14, 0]],
    ![![21, -7, -28], ![-14, -7, -21], ![0, -14, 0]],
    ![![21, -7, -28], ![-14, -7, -21], ![0, -14, 0]],
    ![![21, -7, -28], ![-14, -7, -21], ![0, -14, 0]],
    ![![21, -7, -28], ![-14, -7, -21], ![0, -14, 0]],
    ![![21, -7, -28], ![-14, -7, -21], ![0, -14, 0]]]

/-- The coordinate frames for line 1. -/
def candidate26OrdinaryD7FramesRows01 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![21, -7, 28], ![-14, -7, 21], ![0, -14, 0]],
    ![![21, -7, 28], ![-14, -7, 21], ![0, -14, 0]],
    ![![21, -7, 28], ![-14, -7, 21], ![0, -14, 0]],
    ![![21, -7, 28], ![-14, -7, 21], ![0, -14, 0]],
    ![![21, -7, 28], ![-14, -7, 21], ![0, -14, 0]],
    ![![21, -7, 28], ![-14, -7, 21], ![0, -14, 0]],
    ![![21, -7, 28], ![-14, -7, 21], ![0, -14, 0]],
    ![![21, -7, 28], ![-14, -7, 21], ![0, -14, 0]]]

/-- The coordinate frames for line 2. -/
def candidate26OrdinaryD7FramesRows02 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![3, 29, -8], ![-3, 6, 29], ![-13, 5, 2]],
    ![![1, 9, 40], ![-9, -18, 11], ![10, -8, 8]],
    ![![4, 12, -38], ![-5, 20, 9], ![-13, 3, -6]],
    ![![12, 20, 26], ![-3, -12, 25], ![-11, 5, 10]],
    ![![9, 1, 40], ![10, 19, -3], ![-8, 10, 8]],
    ![![9, 17, -32], ![17, 8, 15], ![-3, 13, 6]],
    ![![24, 16, -10], ![1, 10, 27], ![-5, 13, -2]],
    ![![15, 23, 16], ![12, 3, -25], ![-5, 11, -10]]]

/-- The coordinate frames for line 3. -/
def candidate26OrdinaryD7FramesRows03 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![3, 29, 8], ![-3, 6, -29], ![-13, 5, -2]],
    ![![1, 9, -40], ![-9, -18, -11], ![10, -8, -8]],
    ![![4, 12, 38], ![-5, 20, -9], ![-13, 3, 6]],
    ![![12, 20, -26], ![-3, -12, -25], ![-11, 5, -10]],
    ![![9, 1, -40], ![10, 19, 3], ![-8, 10, -8]],
    ![![9, 17, 32], ![17, 8, -15], ![-3, 13, -6]],
    ![![24, 16, 10], ![1, 10, -27], ![-5, 13, 2]],
    ![![15, 23, -16], ![12, 3, 25], ![-5, 11, 10]]]

/-- The coordinate frames for line 4. -/
def candidate26OrdinaryD7FramesRows04 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![3, 29, -8], ![12, -3, -25], ![-8, 2, -16]],
    ![![3, 29, 8], ![12, -3, 25], ![-8, 2, 16]],
    ![![12, -20, -26], ![16, 13, -9], ![-3, 5, -18]],
    ![![12, -20, 26], ![16, 13, 9], ![-3, 5, 18]],
    ![![27, -11, -8], ![3, 12, -25], ![-2, -8, -16]],
    ![![27, -11, 8], ![3, 12, 25], ![-2, -8, 16]],
    ![![20, 12, -26], ![8, -19, -9], ![-5, -3, -18]],
    ![![20, 12, 26], ![8, -19, 9], ![-5, -3, 18]]]

/-- The coordinate frames for line 5. -/
def candidate26OrdinaryD7FramesRows05 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![21, 7, -28], ![0, 21, 7], ![-7, 7, -14]],
    ![![21, 7, -28], ![0, 21, 7], ![-7, 7, -14]],
    ![![21, 7, -28], ![0, 21, 7], ![-7, 7, -14]],
    ![![21, 7, -28], ![0, 21, 7], ![-7, 7, -14]],
    ![![21, 7, -28], ![0, 21, 7], ![-7, 7, -14]],
    ![![21, 7, -28], ![0, 21, 7], ![-7, 7, -14]],
    ![![21, 7, -28], ![0, 21, 7], ![-7, 7, -14]],
    ![![21, 7, -28], ![0, 21, 7], ![-7, 7, -14]]]

/-- The coordinate frames for line 6. -/
def candidate26OrdinaryD7FramesRows06 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![21, 7, 28], ![0, 21, -7], ![-7, 7, 14]],
    ![![21, 7, 28], ![0, 21, -7], ![-7, 7, 14]],
    ![![21, 7, 28], ![0, 21, -7], ![-7, 7, 14]],
    ![![21, 7, 28], ![0, 21, -7], ![-7, 7, 14]],
    ![![21, 7, 28], ![0, 21, -7], ![-7, 7, 14]],
    ![![21, 7, 28], ![0, 21, -7], ![-7, 7, 14]],
    ![![21, 7, 28], ![0, 21, -7], ![-7, 7, 14]],
    ![![21, 7, 28], ![0, 21, -7], ![-7, 7, 14]]]

/-- The coordinate frames for line 7. -/
def candidate26OrdinaryD7FramesRows07 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, 28, 14], ![14, 7, -21], ![-7, 7, -14]],
    ![![0, 28, 14], ![14, 7, -21], ![-7, 7, -14]],
    ![![0, 28, 14], ![14, 7, -21], ![-7, 7, -14]],
    ![![0, 28, 14], ![14, 7, -21], ![-7, 7, -14]],
    ![![0, 28, 14], ![14, 7, -21], ![-7, 7, -14]],
    ![![0, 28, 14], ![14, 7, -21], ![-7, 7, -14]],
    ![![0, 28, 14], ![14, 7, -21], ![-7, 7, -14]],
    ![![0, 28, 14], ![14, 7, -21], ![-7, 7, -14]]]

/-- The coordinate frames for line 8. -/
def candidate26OrdinaryD7FramesRows08 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, 28, -14], ![14, 7, 21], ![-7, 7, 14]],
    ![![0, 28, -14], ![14, 7, 21], ![-7, 7, 14]],
    ![![0, 28, -14], ![14, 7, 21], ![-7, 7, 14]],
    ![![0, 28, -14], ![14, 7, 21], ![-7, 7, 14]],
    ![![0, 28, -14], ![14, 7, 21], ![-7, 7, 14]],
    ![![0, 28, -14], ![14, 7, 21], ![-7, 7, 14]],
    ![![0, 28, -14], ![14, 7, 21], ![-7, 7, 14]],
    ![![0, 28, -14], ![14, 7, 21], ![-7, 7, 14]]]

/-- The coordinate frames for line 9. -/
def candidate26OrdinaryD7FramesRows09 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, -28, 14], ![14, -7, -21], ![-7, -7, -14]],
    ![![0, -28, 14], ![14, -7, -21], ![-7, -7, -14]],
    ![![0, -28, 14], ![14, -7, -21], ![-7, -7, -14]],
    ![![0, -28, 14], ![14, -7, -21], ![-7, -7, -14]],
    ![![0, -28, 14], ![14, -7, -21], ![-7, -7, -14]],
    ![![0, -28, 14], ![14, -7, -21], ![-7, -7, -14]],
    ![![0, -28, 14], ![14, -7, -21], ![-7, -7, -14]],
    ![![0, -28, 14], ![14, -7, -21], ![-7, -7, -14]]]

/-- The coordinate frames for line 10. -/
def candidate26OrdinaryD7FramesRows10 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![0, -28, -14], ![14, -7, 21], ![-7, -7, 14]],
    ![![0, -28, -14], ![14, -7, 21], ![-7, -7, 14]],
    ![![0, -28, -14], ![14, -7, 21], ![-7, -7, 14]],
    ![![0, -28, -14], ![14, -7, 21], ![-7, -7, 14]],
    ![![0, -28, -14], ![14, -7, 21], ![-7, -7, 14]],
    ![![0, -28, -14], ![14, -7, 21], ![-7, -7, 14]],
    ![![0, -28, -14], ![14, -7, 21], ![-7, -7, 14]],
    ![![0, -28, -14], ![14, -7, 21], ![-7, -7, 14]]]

/-- The coordinate frames for line 11. -/
def candidate26OrdinaryD7FramesRows11 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![21, -7, -28], ![0, -21, 7], ![-7, -7, -14]],
    ![![21, -7, -28], ![0, -21, 7], ![-7, -7, -14]],
    ![![21, -7, -28], ![0, -21, 7], ![-7, -7, -14]],
    ![![21, -7, -28], ![0, -21, 7], ![-7, -7, -14]],
    ![![21, -7, -28], ![0, -21, 7], ![-7, -7, -14]],
    ![![21, -7, -28], ![0, -21, 7], ![-7, -7, -14]],
    ![![21, -7, -28], ![0, -21, 7], ![-7, -7, -14]],
    ![![21, -7, -28], ![0, -21, 7], ![-7, -7, -14]]]

/-- The coordinate frames for line 12. -/
def candidate26OrdinaryD7FramesRows12 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![21, -7, 28], ![0, -21, -7], ![-7, -7, 14]],
    ![![21, -7, 28], ![0, -21, -7], ![-7, -7, 14]],
    ![![21, -7, 28], ![0, -21, -7], ![-7, -7, 14]],
    ![![21, -7, 28], ![0, -21, -7], ![-7, -7, 14]],
    ![![21, -7, 28], ![0, -21, -7], ![-7, -7, 14]],
    ![![21, -7, 28], ![0, -21, -7], ![-7, -7, 14]],
    ![![21, -7, 28], ![0, -21, -7], ![-7, -7, 14]],
    ![![21, -7, 28], ![0, -21, -7], ![-7, -7, 14]]]

/-- The coordinate frames for line 13. -/
def candidate26OrdinaryD7FramesRows13 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![3, -29, -8], ![12, 3, -25], ![-8, -2, -16]],
    ![![3, -29, 8], ![12, 3, 25], ![-8, -2, 16]],
    ![![12, 20, -26], ![16, -13, -9], ![-3, -5, -18]],
    ![![12, 20, 26], ![16, -13, 9], ![-3, -5, 18]],
    ![![27, 11, -8], ![3, -12, -25], ![-2, 8, -16]],
    ![![27, 11, 8], ![3, -12, 25], ![-2, 8, 16]],
    ![![20, -12, -26], ![8, 19, -9], ![-5, 3, -18]],
    ![![20, -12, 26], ![8, 19, 9], ![-5, 3, 18]]]

/-- The coordinate frames for line 14. -/
def candidate26OrdinaryD7FramesRows14 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![3, -29, -8], ![-3, -6, 29], ![-13, -5, 2]],
    ![![1, -9, 40], ![-9, 18, 11], ![10, 8, 8]],
    ![![4, -12, -38], ![-5, -20, 9], ![-13, -3, -6]],
    ![![12, -20, 26], ![-3, 12, 25], ![-11, -5, 10]],
    ![![9, -1, 40], ![10, -19, -3], ![-8, -10, 8]],
    ![![9, -17, -32], ![17, -8, 15], ![-3, -13, 6]],
    ![![24, -16, -10], ![1, -10, 27], ![-5, -13, -2]],
    ![![15, -23, 16], ![12, -3, -25], ![-5, -11, -10]]]

/-- The coordinate frames for line 15. -/
def candidate26OrdinaryD7FramesRows15 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![3, -29, 8], ![-3, -6, -29], ![-13, -5, -2]],
    ![![1, -9, -40], ![-9, 18, -11], ![10, 8, -8]],
    ![![4, -12, 38], ![-5, -20, -9], ![-13, -3, 6]],
    ![![12, -20, -26], ![-3, 12, -25], ![-11, -5, -10]],
    ![![9, -1, -40], ![10, -19, 3], ![-8, -10, -8]],
    ![![9, -17, 32], ![17, -8, -15], ![-3, -13, -6]],
    ![![24, -16, 10], ![1, -10, -27], ![-5, -13, 2]],
    ![![15, -23, -16], ![12, -3, 25], ![-5, -11, 10]]]

/-- The coordinate frames for line 16. -/
def candidate26OrdinaryD7FramesRows16 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![7, -21, 28], ![7, -14, -21], ![14, 0, 0]],
    ![![7, -21, 28], ![7, -14, -21], ![14, 0, 0]],
    ![![7, -21, 28], ![7, -14, -21], ![14, 0, 0]],
    ![![7, -21, 28], ![7, -14, -21], ![14, 0, 0]],
    ![![7, -21, 28], ![7, -14, -21], ![14, 0, 0]],
    ![![7, -21, 28], ![7, -14, -21], ![14, 0, 0]],
    ![![7, -21, 28], ![7, -14, -21], ![14, 0, 0]],
    ![![7, -21, 28], ![7, -14, -21], ![14, 0, 0]]]

/-- The coordinate frames for line 17. -/
def candidate26OrdinaryD7FramesRows17 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![7, -21, -28], ![7, -14, 21], ![14, 0, 0]],
    ![![7, -21, -28], ![7, -14, 21], ![14, 0, 0]],
    ![![7, -21, -28], ![7, -14, 21], ![14, 0, 0]],
    ![![7, -21, -28], ![7, -14, 21], ![14, 0, 0]],
    ![![7, -21, -28], ![7, -14, 21], ![14, 0, 0]],
    ![![7, -21, -28], ![7, -14, 21], ![14, 0, 0]],
    ![![7, -21, -28], ![7, -14, 21], ![14, 0, 0]],
    ![![7, -21, -28], ![7, -14, 21], ![14, 0, 0]]]

/-- Coordinate frames for lines 0 through 2. -/
def candidate26OrdinaryD7FramesGroup0 : Fin 3 → Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD7FramesRows00, candidate26OrdinaryD7FramesRows01,
    candidate26OrdinaryD7FramesRows02]

/-- Coordinate frames for lines 3 through 5. -/
def candidate26OrdinaryD7FramesGroup1 : Fin 3 → Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD7FramesRows03, candidate26OrdinaryD7FramesRows04,
    candidate26OrdinaryD7FramesRows05]

/-- Coordinate frames for lines 6 through 8. -/
def candidate26OrdinaryD7FramesGroup2 : Fin 3 → Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD7FramesRows06, candidate26OrdinaryD7FramesRows07,
    candidate26OrdinaryD7FramesRows08]

/-- Coordinate frames for lines 9 through 11. -/
def candidate26OrdinaryD7FramesGroup3 : Fin 3 → Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD7FramesRows09, candidate26OrdinaryD7FramesRows10,
    candidate26OrdinaryD7FramesRows11]

/-- Coordinate frames for lines 12 through 14. -/
def candidate26OrdinaryD7FramesGroup4 : Fin 3 → Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD7FramesRows12, candidate26OrdinaryD7FramesRows13,
    candidate26OrdinaryD7FramesRows14]

/-- Coordinate frames for lines 15 through 17. -/
def candidate26OrdinaryD7FramesGroup5 : Fin 3 → Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![candidate26OrdinaryD7FramesRows15, candidate26OrdinaryD7FramesRows16,
    candidate26OrdinaryD7FramesRows17]

/-- The indexed forms or coordinate frames used in candidate 26 ordinary d 7 frames. -/
def candidate26OrdinaryD7Frames (l : Fin 18) (j : Fin 8) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      candidate26OrdinaryD7FramesGroup0
      (Fin.append
        candidate26OrdinaryD7FramesGroup1
        candidate26OrdinaryD7FramesGroup2))
    (Fin.append
      candidate26OrdinaryD7FramesGroup3
      (Fin.append
        candidate26OrdinaryD7FramesGroup4
        candidate26OrdinaryD7FramesGroup5))) l j

/-- The candidate 26 ordinary d 7 line data used in the quadratic-form certificates. -/
def candidate26OrdinaryD7Line (r : SplitPrimeChart 17) : Fin 18 :=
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

theorem candidate26OrdinaryD7Matrices :
    ∀ l j,
      scaledMatrixTransferCheck ((17 : ℤ) • candidate26FullSeedMatrix)
          splitPrimeOrdinaryMatrix (candidate26OrdinaryD7Frames l j) 119 =
        true :=
  by decide +kernel

theorem candidate26OrdinaryD7Isotropic :
    ∀ r,
      (17 : ℤ) ∣ splitPrimeNorm (splitPrimeChartVector r) →
        ∀ j,
          residueDivisibilityCheck
              (candidate26OrdinaryD7Frames (candidate26OrdinaryD7Line r) j) 17
              (splitPrimeChartVector r) =
            true :=
  by decide +kernel

end Freely290
