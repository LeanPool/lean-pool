/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.Candidate25FullUpgradeTargets

/-! # Candidate 25 proper quaternary inclusions

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The candidate 25 proper quaternary inclusions source data used in the quadratic-form
certificates.
-/
def candidate25ProperQuaternaryInclusionsSource (r : Fin 121) : Fin 848 :=
  (#[37, 41, 60, 62, 67, 68, 71, 73, 77, 78, 79, 82, 83, 84, 86, 88, 90, 92, 93, 94, 96,
          97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 115, 117,
          120, 121, 122, 123, 124, 125, 127, 129, 131, 132, 133, 134, 135, 136, 137, 138,
          140, 141, 142, 143, 144, 145, 147, 149, 150, 151, 152, 153, 154, 155, 156, 157,
          158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173,
          174, 175, 176, 177, 178, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190,
          191, 192, 193, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
          208, 209, 210, 211] :
        Array (Fin 848)).getD
    r.val 0

/-- The candidate 25 proper quaternary inclusions dest data used in the quadratic-form certificates.
-/
def candidate25ProperQuaternaryInclusionsDest (r : Fin 121) : Fin 848 :=
  (#[157, 700, 242, 251, 275, 276, 293, 297, 308, 312, 314, 326, 333, 337, 342, 351, 361,
          370, 376, 385, 391, 395, 396, 404, 413, 416, 417, 423, 427, 428, 434, 443, 446,
          453, 457, 462, 470, 485, 489, 495, 504, 506, 509, 514, 522, 534, 535, 541, 543,
          545, 546, 550, 552, 561, 564, 571, 575, 578, 580, 589, 599, 603, 607, 613, 622,
          626, 630, 631, 633, 639, 648, 651, 652, 658, 660, 662, 663, 667, 669, 676, 678,
          681, 688, 691, 694, 696, 700, 705, 709, 714, 722, 728, 737, 739, 743, 747, 748,
          750, 756, 765, 768, 769, 775, 777, 779, 783, 785, 792, 794, 797, 802, 806, 809,
          810, 814, 818, 822, 828, 833, 837, 841] :
        Array (Fin 848)).getD
    r.val 0

/-- Certificate table entries 0 through 7. -/
def candidate25ProperQuaternaryInclusionsMapRows00 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, -13], ![0, -1, 0, 0], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -1, 14], ![0, -1, 0, 2], ![0, 0, -1, -5], ![0, 0, 0, 4]],
    ![![1, 0, -1, -12], ![0, -1, 0, 2], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -1, -15], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -14], ![0, -1, 0, -2], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -1, 9], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 6], ![0, -1, 0, 4], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]]]

/-- Certificate table entries 8 through 15. -/
def candidate25ProperQuaternaryInclusionsMapRows01 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, -13], ![0, -1, 0, 1], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -1, -14], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -11], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -13], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 6], ![0, -1, 0, 2], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -13], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -13], ![0, -1, 0, 1], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -1, 3], ![0, -1, 0, 7], ![0, 0, -1, 2], ![0, 0, 0, 2]]]

/-- Certificate table entries 16 through 23. -/
def candidate25ProperQuaternaryInclusionsMapRows02 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 8], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 2], ![0, 0, -1, 0], ![0, 0, 0, 2]],
    ![![1, 0, -1, -5], ![0, -1, 0, 5], ![0, 0, -1, -2], ![0, 0, 0, 2]],
    ![![1, 0, -1, -13], ![0, -1, 0, -5], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -1, 6], ![0, -1, 0, 6], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 2], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -14], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 1], ![0, -1, 0, 0], ![0, 0, -1, -3], ![0, 0, 0, 2]]]

/-- Certificate table entries 24 through 31. -/
def candidate25ProperQuaternaryInclusionsMapRows03 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 7], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 6], ![0, -1, 0, 6], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 2], ![0, 0, -1, 0], ![0, 0, 0, 2]],
    ![![1, 0, -1, -9], ![0, -1, 0, 2], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 8], ![0, 0, -1, 4], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 5], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -9], ![0, -1, 0, 0], ![0, 0, -1, 3], ![0, 0, 0, -2]]]

/-- Certificate table entries 32 through 39. -/
def candidate25ProperQuaternaryInclusionsMapRows04 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 6], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -13], ![0, -1, 0, 1], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 2], ![0, 0, -1, 0], ![0, 0, 0, 2]],
    ![![1, 0, -1, 3], ![0, -1, 0, 0], ![0, 0, -1, -3], ![0, 0, 0, 2]],
    ![![1, 0, -1, 6], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -13], ![0, -1, 0, -4], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -1, -10], ![0, -1, 0, 2], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -1, -11], ![0, -1, 0, -2], ![0, 0, -1, 1], ![0, 0, 0, -2]]]

/-- Certificate table entries 40 through 47. -/
def candidate25ProperQuaternaryInclusionsMapRows05 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 7], ![0, -1, 0, 5], ![0, 0, -1, 0], ![0, 0, 0, 2]],
    ![![1, 0, -1, -3], ![0, -1, 0, 0], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -1, 5], ![0, -1, 0, 9], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, 3], ![0, -1, 0, 6], ![0, 0, -1, 0], ![0, 0, 0, 2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 6], ![0, 0, -1, 5], ![0, 0, 0, 2]],
    ![![1, 0, -1, 6], ![0, -1, 0, 4], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -5], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -1, -8], ![0, -1, 0, -4], ![0, 0, -1, -1], ![0, 0, 0, -2]]]

/-- Certificate table entries 48 through 55. -/
def candidate25ProperQuaternaryInclusionsMapRows06 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 5], ![0, -1, 0, 4], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 6], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, 9], ![0, -1, 0, 6], ![0, 0, -1, 4], ![0, 0, 0, 2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 4], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 4], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, -8], ![0, -1, 0, -6], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -5], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -1, 3], ![0, -1, 0, 6], ![0, 0, -1, 0], ![0, 0, 0, 2]]]

/-- Certificate table entries 56 through 63. -/
def candidate25ProperQuaternaryInclusionsMapRows07 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 7], ![0, -1, 0, 3], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, -12], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 4], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 6], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -8], ![0, -1, 0, -2], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -10], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -5], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -1, -9], ![0, -1, 0, 0], ![0, 0, -1, 3], ![0, 0, 0, -2]]]

/-- Certificate table entries 64 through 71. -/
def candidate25ProperQuaternaryInclusionsMapRows08 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 7], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -10], ![0, -1, 0, -2], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -12], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -12], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 5], ![0, -1, 0, 6], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 6], ![0, -1, 0, 2], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -9], ![0, -1, 0, 2], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -1, -11], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]]]

/-- Certificate table entries 72 through 79. -/
def candidate25ProperQuaternaryInclusionsMapRows09 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, -9], ![0, -1, 0, -4], ![0, 0, -1, -5], ![0, 0, 0, -2]],
    ![![1, 0, -1, 9], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -1], ![0, -1, 0, 9], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -11], ![0, -1, 0, -4], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 4], ![0, -1, 0, 4], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 6], ![0, -1, 0, 6], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 2], ![0, 0, -1, -1], ![0, 0, 0, 2]]]

/-- Certificate table entries 80 through 87. -/
def candidate25ProperQuaternaryInclusionsMapRows10 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, -11], ![0, -1, 0, -3], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -1, 9], ![0, -1, 0, 4], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, -11], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -6], ![0, -1, 0, 2], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -4], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -11], ![0, -1, 0, -3], ![0, 0, -1, -2], ![0, 0, 0, -2]]]

/-- Certificate table entries 88 through 95. -/
def candidate25ProperQuaternaryInclusionsMapRows11 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 5], ![0, -1, 0, 6], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, 9], ![0, -1, 0, 4], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -3], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -3], ![0, 0, -1, -4], ![0, 0, 0, -2]],
    ![![1, 0, -1, 5], ![0, -1, 0, 1], ![0, 0, -1, -2], ![0, 0, 0, 2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 4], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, -11], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, 2]]]

/-- Certificate table entries 96 through 103. -/
def candidate25ProperQuaternaryInclusionsMapRows12 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, -9], ![0, -1, 0, -2], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -10], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -4], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 6], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -10], ![0, -1, 0, -4], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -1, -10], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]]]

/-- Certificate table entries 104 through 111. -/
def candidate25ProperQuaternaryInclusionsMapRows13 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, 6], ![0, -1, 0, 6], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -1, -11], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 9], ![0, -1, 0, 2], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, 9], ![0, -1, 0, 2], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -3], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 4], ![0, 0, -1, 0], ![0, 0, 0, 2]],
    ![![1, 0, -1, -9], ![0, -1, 0, -3], ![0, 0, -1, 0], ![0, 0, 0, -2]]]

/-- Certificate table entries 112 through 119. -/
def candidate25ProperQuaternaryInclusionsMapRows14 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, -9], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -1, -6], ![0, -1, 0, -6], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -1, 7], ![0, -1, 0, 4], ![0, 0, -1, 4], ![0, 0, 0, 2]],
    ![![1, 0, -1, -7], ![0, -1, 0, 2], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -1, 5], ![0, -1, 0, 2], ![0, 0, -1, -2], ![0, 0, 0, 2]],
    ![![1, 0, -1, 8], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -1, -10], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -1, 9], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]]]

/-- Certificate table entries 120 through 120. -/
def candidate25ProperQuaternaryInclusionsMapRows15 : Fin 1 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -1, -7], ![0, -1, 0, -1], ![0, 0, -1, 2], ![0, 0, 0, -2]]]

/-- The candidate 25 proper quaternary inclusions map data used in the quadratic-form certificates.
-/
def candidate25ProperQuaternaryInclusionsMap (r : Fin 121) : Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          candidate25ProperQuaternaryInclusionsMapRows00
          candidate25ProperQuaternaryInclusionsMapRows01)
        (Fin.append
          candidate25ProperQuaternaryInclusionsMapRows02
          candidate25ProperQuaternaryInclusionsMapRows03))
      (Fin.append
        (Fin.append
          candidate25ProperQuaternaryInclusionsMapRows04
          candidate25ProperQuaternaryInclusionsMapRows05)
        (Fin.append
          candidate25ProperQuaternaryInclusionsMapRows06
          candidate25ProperQuaternaryInclusionsMapRows07)))
    (Fin.append
      (Fin.append
        (Fin.append
          candidate25ProperQuaternaryInclusionsMapRows08
          candidate25ProperQuaternaryInclusionsMapRows09)
        (Fin.append
          candidate25ProperQuaternaryInclusionsMapRows10
          candidate25ProperQuaternaryInclusionsMapRows11))
      (Fin.append
        (Fin.append
          candidate25ProperQuaternaryInclusionsMapRows12
          candidate25ProperQuaternaryInclusionsMapRows13)
        (Fin.append
          candidate25ProperQuaternaryInclusionsMapRows14
          candidate25ProperQuaternaryInclusionsMapRows15)))) r

private def candidate25ProperQuaternaryInclusionsTest (r : Fin 121) : Bool :=
  matrixSubformCheck
    (candidate25FullUpgradeQuadTarget (candidate25ProperQuaternaryInclusionsSource r))
    (candidate25FullUpgradeQuadTarget (candidate25ProperQuaternaryInclusionsDest r))
    (candidate25ProperQuaternaryInclusionsMap r)

private theorem candidate25ProperQuaternaryInclusionsTile0 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 0 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile1 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 8 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile2 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 16 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile3 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 24 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile4 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 32 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile5 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 40 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile6 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 48 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile7 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 56 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile8 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 64 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile9 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 72 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile10 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 80 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile11 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 88 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile12 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 96 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile13 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 104 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile14 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 112 = true := by
  decide +kernel
private theorem candidate25ProperQuaternaryInclusionsTile15 :
    finiteBoolTile candidate25ProperQuaternaryInclusionsTest 3 120 = true := by
  decide +kernel

private theorem candidate25ProperQuaternaryInclusionsValid :
    ∀ r : Fin 121, candidate25ProperQuaternaryInclusionsTest r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 16) (by decide)
  intro i
  fin_cases i
  · exact candidate25ProperQuaternaryInclusionsTile0
  · exact candidate25ProperQuaternaryInclusionsTile1
  · exact candidate25ProperQuaternaryInclusionsTile2
  · exact candidate25ProperQuaternaryInclusionsTile3
  · exact candidate25ProperQuaternaryInclusionsTile4
  · exact candidate25ProperQuaternaryInclusionsTile5
  · exact candidate25ProperQuaternaryInclusionsTile6
  · exact candidate25ProperQuaternaryInclusionsTile7
  · exact candidate25ProperQuaternaryInclusionsTile8
  · exact candidate25ProperQuaternaryInclusionsTile9
  · exact candidate25ProperQuaternaryInclusionsTile10
  · exact candidate25ProperQuaternaryInclusionsTile11
  · exact candidate25ProperQuaternaryInclusionsTile12
  · exact candidate25ProperQuaternaryInclusionsTile13
  · exact candidate25ProperQuaternaryInclusionsTile14
  · exact candidate25ProperQuaternaryInclusionsTile15

theorem candidate25ProperQuaternaryInclusions_of_anchor (r : Fin 121) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (h :
      ∀ g : (Fin 4 → ℤ) →ₗ[ℤ] M,
        Q.comp g =
            (candidate25FullUpgradeQuadTarget
                (candidate25ProperQuaternaryInclusionsDest r)).toQuadraticForm' →
          Universal Q)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate25FullUpgradeQuadTarget
            (candidate25ProperQuaternaryInclusionsSource r)).toQuadraticForm') :
    Universal Q :=
  by
  apply h (f.comp (candidate25ProperQuaternaryInclusionsMap r).toLin')
  apply QuadraticMap.ext
  intro x
  exact
    (congrArg
          (fun R : QuadraticForm ℤ (Fin 4 → ℤ) ↦
            R ((candidate25ProperQuaternaryInclusionsMap r).toLin' x))
          hf).trans
      (congrArg (fun R : QuadraticForm ℤ (Fin 4 → ℤ) ↦ R x)
        (matrixSubformCheck_sound (candidate25ProperQuaternaryInclusionsValid r)))

end Freely290
