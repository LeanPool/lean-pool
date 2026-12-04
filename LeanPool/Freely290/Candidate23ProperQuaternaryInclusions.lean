/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.Candidate23FullUpgradeTargets

/-! # Candidate 23 proper quaternary inclusions

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The candidate 23 proper quaternary inclusions source data used in the quadratic-form
certificates.
-/
def candidate23ProperQuaternaryInclusionsSource (r : Fin 148) : Fin 963 :=
  (#[32, 39, 47, 50, 52, 63, 67, 70, 74, 75, 83, 84, 87, 88, 89, 90, 92, 95, 96, 97, 98,
          100, 101, 102, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119,
          120, 121, 122, 124, 128, 129, 130, 131, 133, 135, 137, 138, 140, 141, 142, 143,
          144, 145, 146, 147, 148, 150, 151, 152, 153, 155, 156, 158, 159, 160, 161, 162,
          163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179,
          180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195,
          196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211,
          212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227,
          228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 241, 242, 243] :
        Array (Fin 963)).getD
    r.val 0

/-- The candidate 23 proper quaternary inclusions dest data used in the quadratic-form certificates.
-/
def candidate23ProperQuaternaryInclusionsDest (r : Fin 148) : Fin 963 :=
  (#[312, 384, 440, 841, 484, 261, 277, 667, 310, 313, 341, 769, 348, 803, 356, 360, 372,
          388, 389, 395, 398, 408, 416, 421, 432, 437, 440, 442, 444, 448, 451, 456, 464,
          466, 471, 475, 476, 483, 484, 488, 499, 515, 521, 524, 530, 542, 553, 558, 563,
          568, 570, 574, 577, 581, 589, 591, 594, 596, 600, 601, 608, 612, 623, 626, 639,
          640, 646, 649, 655, 659, 667, 672, 678, 681, 683, 688, 691, 693, 695, 699, 702,
          707, 715, 717, 721, 724, 725, 726, 733, 734, 738, 748, 750, 753, 757, 766, 767,
          773, 776, 782, 785, 792, 797, 803, 806, 808, 813, 816, 817, 819, 822, 825, 830,
          836, 838, 841, 843, 846, 847, 848, 855, 856, 860, 870, 871, 874, 878, 887, 888,
          893, 896, 902, 906, 913, 917, 922, 925, 926, 930, 933, 935, 937, 941, 944, 948,
          956, 959, 960] :
        Array (Fin 963)).getD
    r.val 0

/-- Certificate table entries 0 through 7. -/
def candidate23ProperQuaternaryInclusionsMapRows00 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 14], ![0, -1, 0, 7], ![0, 0, -1, 2], ![0, 0, 0, 3]],
    ![![1, 0, -2, 14], ![0, -1, 0, 6], ![0, 0, -1, 2], ![0, 0, 0, 3]],
    ![![1, 0, -2, -5], ![0, -1, 0, 3], ![0, 0, -1, 7], ![0, 0, 0, -3]],
    ![![1, 0, -2, 21], ![0, -1, 0, 5], ![0, 0, -1, 3], ![0, 0, 0, 4]],
    ![![1, 0, -2, 14], ![0, -1, 0, 6], ![0, 0, -1, 2], ![0, 0, 0, 3]],
    ![![1, 0, -2, 5], ![0, -1, 0, 7], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -15], ![0, -1, 0, -1], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 10], ![0, -1, 0, 2], ![0, 0, -1, -2], ![0, 0, 0, 3]]]

/-- Certificate table entries 8 through 15. -/
def candidate23ProperQuaternaryInclusionsMapRows01 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -15], ![0, -1, 0, 0], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -17], ![0, -1, 0, -1], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -2, 3], ![0, -1, 0, 9], ![0, 0, -1, 4], ![0, 0, 0, 2]],
    ![![1, 0, -2, 11], ![0, -1, 0, 10], ![0, 0, -1, 2], ![0, 0, 0, 3]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, -17], ![0, -1, 0, -3], ![0, 0, -1, 0], ![0, 0, 0, -3]],
    ![![1, 0, -2, -12], ![0, -1, 0, -2], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 3], ![0, 0, -1, 1], ![0, 0, 0, 2]]]

/-- Certificate table entries 16 through 23. -/
def candidate23ProperQuaternaryInclusionsMapRows02 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 8], ![0, -1, 0, 2], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -2, -11], ![0, -1, 0, 1], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -13], ![0, -1, 0, -4], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -15], ![0, -1, 0, -1], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 4], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, -15], ![0, -1, 0, -2], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -2, 2], ![0, -1, 0, 6], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 1], ![0, 0, -1, 1], ![0, 0, 0, 2]]]

/-- Certificate table entries 24 through 31. -/
def candidate23ProperQuaternaryInclusionsMapRows03 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -11], ![0, -1, 0, -5], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, 4], ![0, -1, 0, 4], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -7], ![0, -1, 0, -3], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -16], ![0, -1, 0, -2], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 4], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, -15], ![0, -1, 0, -1], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -11], ![0, -1, 0, -5], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, 3], ![0, -1, 0, 6], ![0, 0, -1, 0], ![0, 0, 0, 2]]]

/-- Certificate table entries 32 through 39. -/
def candidate23ProperQuaternaryInclusionsMapRows04 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 8], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 1], ![0, -1, 0, 4], ![0, 0, -1, -2], ![0, 0, 0, 2]],
    ![![1, 0, -2, 6], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 3], ![0, -1, 0, 2], ![0, 0, -1, -2], ![0, 0, 0, 2]],
    ![![1, 0, -2, 0], ![0, -1, 0, 0], ![0, 0, -1, -3], ![0, 0, 0, 2]],
    ![![1, 0, -2, -14], ![0, -1, 0, -4], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -2, -12], ![0, -1, 0, -2], ![0, 0, -1, -3], ![0, 0, 0, -2]]]

/-- Certificate table entries 40 through 47. -/
def candidate23ProperQuaternaryInclusionsMapRows05 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 5], ![0, -1, 0, 5], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -10], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 8], ![0, -1, 0, 6], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 8], ![0, -1, 0, 6], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -2, -11], ![0, -1, 0, -1], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -2], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -2, 8], ![0, -1, 0, 2], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 5], ![0, 0, -1, 1], ![0, 0, 0, 2]]]

/-- Certificate table entries 48 through 55. -/
def candidate23ProperQuaternaryInclusionsMapRows06 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -5], ![0, -1, 0, -1], ![0, 0, -1, 4], ![0, 0, 0, -2]],
    ![![1, 0, -2, 3], ![0, -1, 0, 1], ![0, 0, -1, -3], ![0, 0, 0, 2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -1], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -12], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -13], ![0, -1, 0, -3], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -11], ![0, -1, 0, -3], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -11], ![0, -1, 0, -1], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 5], ![0, -1, 0, 3], ![0, 0, -1, -1], ![0, 0, 0, 2]]]

/-- Certificate table entries 56 through 63. -/
def candidate23ProperQuaternaryInclusionsMapRows07 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -14], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -5], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -2, 3], ![0, -1, 0, 6], ![0, 0, -1, -2], ![0, 0, 0, 2]],
    ![![1, 0, -2, 6], ![0, -1, 0, 2], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 8], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 5], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, -10], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, -2]]]

/-- Certificate table entries 64 through 71. -/
def candidate23ProperQuaternaryInclusionsMapRows08 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 8], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 3], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -7], ![0, -1, 0, -1], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 5], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -2, -14], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 4], ![0, -1, 0, 2], ![0, 0, -1, -3], ![0, 0, 0, 2]],
    ![![1, 0, -2, -1], ![0, -1, 0, -1], ![0, 0, -1, 5], ![0, 0, 0, -2]],
    ![![1, 0, -2, -13], ![0, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, -2]]]

/-- Certificate table entries 72 through 79. -/
def candidate23ProperQuaternaryInclusionsMapRows09 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -12], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -14], ![0, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 4], ![0, 0, -1, 4], ![0, 0, 0, 2]],
    ![![1, 0, -2, -13], ![0, -1, 0, -3], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -13], ![0, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, -7], ![0, -1, 0, 0], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -13], ![0, -1, 0, 1], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -2, 11], ![0, -1, 0, 1], ![0, 0, -1, 2], ![0, 0, 0, 2]]]

/-- Certificate table entries 80 through 87. -/
def candidate23ProperQuaternaryInclusionsMapRows10 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 9], ![0, -1, 0, 4], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, -1], ![0, -1, 0, 3], ![0, 0, -1, -4], ![0, 0, 0, 2]],
    ![![1, 0, -2, -11], ![0, -1, 0, 1], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 1], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -11], ![0, -1, 0, -3], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -13], ![0, -1, 0, 1], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 8], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -10], ![0, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, 0, -2]]]

/-- Certificate table entries 88 through 95. -/
def candidate23ProperQuaternaryInclusionsMapRows11 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 7], ![0, -1, 0, 1], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -12], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 1], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 1], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -12], ![0, -1, 0, -2], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -2, -11], ![0, -1, 0, -3], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 1], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 5], ![0, 0, 0, 2]]]

/-- Certificate table entries 96 through 103. -/
def candidate23ProperQuaternaryInclusionsMapRows12 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -11], ![0, -1, 0, -2], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, -3], ![0, -1, 0, 1], ![0, 0, -1, -4], ![0, 0, 0, 2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -2], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -5], ![0, -1, 0, -5], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -11], ![0, -1, 0, -2], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, -6], ![0, -1, 0, 0], ![0, 0, -1, 3], ![0, 0, 0, -2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -3], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -5], ![0, 0, -1, -1], ![0, 0, 0, -2]]]

/-- Certificate table entries 104 through 111. -/
def candidate23ProperQuaternaryInclusionsMapRows13 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 7], ![0, -1, 0, 5], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, -12], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 0], ![0, -1, 0, 8], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -8], ![0, -1, 0, -4], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -1], ![0, -1, 0, 0], ![0, 0, -1, -4], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 3], ![0, 0, 0, 2]],
    ![![1, 0, -2, -1], ![0, -1, 0, 1], ![0, 0, -1, -4], ![0, 0, 0, 2]]]

/-- Certificate table entries 112 through 119. -/
def candidate23ProperQuaternaryInclusionsMapRows14 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 9], ![0, -1, 0, 2], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 7], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 2], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, -13], ![0, -1, 0, -1], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -2, -10], ![0, -1, 0, -2], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -3], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, 5], ![0, -1, 0, 0], ![0, 0, -1, -2], ![0, 0, 0, 2]],
    ![![1, 0, -2, 4], ![0, -1, 0, 6], ![0, 0, -1, -1], ![0, 0, 0, 2]]]

/-- Certificate table entries 120 through 127. -/
def candidate23ProperQuaternaryInclusionsMapRows15 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 6], ![0, -1, 0, 6], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 8], ![0, -1, 0, 6], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -3], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -3], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, 10], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -3], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 5], ![0, 0, -1, 0], ![0, 0, 0, 2]],
    ![![1, 0, -2, 6], ![0, -1, 0, 4], ![0, 0, -1, -1], ![0, 0, 0, 2]]]

/-- Certificate table entries 128 through 135. -/
def candidate23ProperQuaternaryInclusionsMapRows16 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -9], ![0, -1, 0, -1], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 3], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 5], ![0, -1, 0, 5], ![0, 0, -1, -1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -12], ![0, -1, 0, 0], ![0, 0, -1, -3], ![0, 0, 0, -2]],
    ![![1, 0, -2, 11], ![0, -1, 0, 2], ![0, 0, -1, 2], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 4], ![0, 0, 0, 2]],
    ![![1, 0, -2, 10], ![0, -1, 0, 2], ![0, 0, -1, 3], ![0, 0, 0, 2]]]

/-- Certificate table entries 136 through 143. -/
def candidate23ProperQuaternaryInclusionsMapRows17 : Fin 8 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, 8], ![0, -1, 0, 4], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 0], ![0, 0, 0, 2]],
    ![![1, 0, -2, 7], ![0, -1, 0, 5], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -11], ![0, -1, 0, -3], ![0, 0, -1, -2], ![0, 0, 0, -2]],
    ![![1, 0, -2, 10], ![0, -1, 0, 2], ![0, 0, -1, 1], ![0, 0, 0, 2]],
    ![![1, 0, -2, -9], ![0, -1, 0, -2], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, -7], ![0, -1, 0, -5], ![0, 0, -1, -1], ![0, 0, 0, -2]],
    ![![1, 0, -2, 9], ![0, -1, 0, 3], ![0, 0, -1, 0], ![0, 0, 0, 2]]]

/-- Certificate table entries 144 through 147. -/
def candidate23ProperQuaternaryInclusionsMapRows18 : Fin 4 → (Matrix (Fin 4) (Fin 4) ℤ) :=
  ![![![1, 0, -2, -9], ![0, -1, 0, -2], ![0, 0, -1, 0], ![0, 0, 0, -2]],
    ![![1, 0, -2, -7], ![0, -1, 0, 0], ![0, 0, -1, 2], ![0, 0, 0, -2]],
    ![![1, 0, -2, -7], ![0, -1, 0, -3], ![0, 0, -1, 1], ![0, 0, 0, -2]],
    ![![1, 0, -2, -10], ![0, -1, 0, -2], ![0, 0, -1, -1], ![0, 0, 0, -2]]]

/-- The candidate 23 proper quaternary inclusions map data used in the quadratic-form certificates.
-/
def candidate23ProperQuaternaryInclusionsMap (r : Fin 148) : Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          candidate23ProperQuaternaryInclusionsMapRows00
          candidate23ProperQuaternaryInclusionsMapRows01)
        (Fin.append
          candidate23ProperQuaternaryInclusionsMapRows02
          candidate23ProperQuaternaryInclusionsMapRows03))
      (Fin.append
        (Fin.append
          candidate23ProperQuaternaryInclusionsMapRows04
          candidate23ProperQuaternaryInclusionsMapRows05)
        (Fin.append
          candidate23ProperQuaternaryInclusionsMapRows06
          (Fin.append
            candidate23ProperQuaternaryInclusionsMapRows07
            candidate23ProperQuaternaryInclusionsMapRows08))))
    (Fin.append
      (Fin.append
        (Fin.append
          candidate23ProperQuaternaryInclusionsMapRows09
          candidate23ProperQuaternaryInclusionsMapRows10)
        (Fin.append
          candidate23ProperQuaternaryInclusionsMapRows11
          (Fin.append
            candidate23ProperQuaternaryInclusionsMapRows12
            candidate23ProperQuaternaryInclusionsMapRows13)))
      (Fin.append
        (Fin.append
          candidate23ProperQuaternaryInclusionsMapRows14
          candidate23ProperQuaternaryInclusionsMapRows15)
        (Fin.append
          candidate23ProperQuaternaryInclusionsMapRows16
          (Fin.append
            candidate23ProperQuaternaryInclusionsMapRows17
            candidate23ProperQuaternaryInclusionsMapRows18))))) r

private def candidate23ProperQuaternaryInclusionsTest (r : Fin 148) : Bool :=
  matrixSubformCheck
    (candidate23FullUpgradeQuadTarget (candidate23ProperQuaternaryInclusionsSource r))
    (candidate23FullUpgradeQuadTarget (candidate23ProperQuaternaryInclusionsDest r))
    (candidate23ProperQuaternaryInclusionsMap r)

private theorem candidate23ProperQuaternaryInclusionsTile0 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 0 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile1 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 8 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile2 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 16 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile3 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 24 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile4 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 32 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile5 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 40 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile6 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 48 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile7 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 56 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile8 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 64 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile9 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 72 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile10 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 80 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile11 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 88 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile12 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 96 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile13 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 104 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile14 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 112 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile15 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 120 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile16 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 128 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile17 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 136 = true := by
  decide +kernel
private theorem candidate23ProperQuaternaryInclusionsTile18 :
    finiteBoolTile candidate23ProperQuaternaryInclusionsTest 3 144 = true := by
  decide +kernel

private theorem candidate23ProperQuaternaryInclusionsValid :
    ∀ r : Fin 148, candidate23ProperQuaternaryInclusionsTest r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 19) (by decide)
  intro i
  fin_cases i
  · exact candidate23ProperQuaternaryInclusionsTile0
  · exact candidate23ProperQuaternaryInclusionsTile1
  · exact candidate23ProperQuaternaryInclusionsTile2
  · exact candidate23ProperQuaternaryInclusionsTile3
  · exact candidate23ProperQuaternaryInclusionsTile4
  · exact candidate23ProperQuaternaryInclusionsTile5
  · exact candidate23ProperQuaternaryInclusionsTile6
  · exact candidate23ProperQuaternaryInclusionsTile7
  · exact candidate23ProperQuaternaryInclusionsTile8
  · exact candidate23ProperQuaternaryInclusionsTile9
  · exact candidate23ProperQuaternaryInclusionsTile10
  · exact candidate23ProperQuaternaryInclusionsTile11
  · exact candidate23ProperQuaternaryInclusionsTile12
  · exact candidate23ProperQuaternaryInclusionsTile13
  · exact candidate23ProperQuaternaryInclusionsTile14
  · exact candidate23ProperQuaternaryInclusionsTile15
  · exact candidate23ProperQuaternaryInclusionsTile16
  · exact candidate23ProperQuaternaryInclusionsTile17
  · exact candidate23ProperQuaternaryInclusionsTile18

theorem candidate23ProperQuaternaryInclusions_of_anchor (r : Fin 148) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (h :
      ∀ g : (Fin 4 → ℤ) →ₗ[ℤ] M,
        Q.comp g =
            (candidate23FullUpgradeQuadTarget
                (candidate23ProperQuaternaryInclusionsDest r)).toQuadraticForm' →
          Universal Q)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate23FullUpgradeQuadTarget
            (candidate23ProperQuaternaryInclusionsSource r)).toQuadraticForm') :
    Universal Q :=
  by
  apply h (f.comp (candidate23ProperQuaternaryInclusionsMap r).toLin')
  apply QuadraticMap.ext
  intro x
  exact
    (congrArg
          (fun R : QuadraticForm ℤ (Fin 4 → ℤ) ↦
            R ((candidate23ProperQuaternaryInclusionsMap r).toLin' x))
          hf).trans
      (congrArg (fun R : QuadraticForm ℤ (Fin 4 → ℤ) ↦ R x)
        (matrixSubformCheck_sound (candidate23ProperQuaternaryInclusionsValid r)))

end Freely290
