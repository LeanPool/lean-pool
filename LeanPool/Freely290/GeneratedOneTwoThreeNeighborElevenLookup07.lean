/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborElevenEscalationRepresentatives

/-! # Generated one two three neighbor eleven lookup 07

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor eleven upgrade lookup 07 00 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At00 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (230, 1),
    (231, 1), (232, 1), (233, 1), (233, 4), (232, 4), (231, 4), (230, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At00_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At00 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 0, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 01 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At01 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (234, 1), (235, 1), (236, 1),
    (237, 1), (238, 1), (239, 1), (239, 4), (238, 4), (237, 4), (236, 4), (235, 4),
    (234, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At01_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At01 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 1, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 02 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At02 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (240, 1), (241, 1), (242, 1), (243, 1),
    (244, 1), (245, 1), (246, 1), (247, 1), (247, 4), (246, 4), (245, 4), (244, 4),
    (243, 4), (242, 4), (241, 4), (240, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At02_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At02 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 2, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 03 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At03 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1),
    (253, 1), (254, 1), (255, 1), (256, 1), (256, 4), (255, 4), (254, 4), (253, 4),
    (252, 4), (251, 4), (250, 4), (249, 4), (248, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At03_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At03 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 3, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 04 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At04 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1),
    (262, 1), (263, 1), (264, 1), (265, 1), (265, 4), (264, 4), (263, 4), (262, 4),
    (261, 4), (260, 4), (259, 4), (258, 4), (257, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At04_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At04 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 4, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 05 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At05 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1),
    (272, 1), (273, 1), (274, 1), (275, 1), (275, 4), (274, 4), (273, 4), (272, 4),
    (271, 4), (270, 4), (269, 4), (268, 4), (267, 4), (266, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At05_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At05 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 5, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 06 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At06 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1),
    (282, 1), (283, 1), (284, 1), (285, 1), (285, 4), (284, 4), (283, 4), (282, 4),
    (281, 4), (280, 4), (279, 4), (278, 4), (277, 4), (276, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At06_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At06 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 6, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 07 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At07 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1),
    (292, 1), (293, 1), (294, 1), (295, 1), (295, 4), (294, 4), (293, 4), (292, 4),
    (291, 4), (290, 4), (289, 4), (288, 4), (287, 4), (286, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At07_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At07 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 7, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 08 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At08 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1),
    (302, 1), (303, 1), (304, 1), (305, 1), (305, 4), (304, 4), (303, 4), (302, 4),
    (301, 4), (300, 4), (299, 4), (298, 4), (297, 4), (296, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At08_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At08 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 8, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 09 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At09 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (286, 3), (287, 3), (288, 3), (289, 3), (290, 3), (291, 3),
    (292, 3), (293, 3), (294, 3), (295, 3), (295, 6), (294, 6), (293, 6), (292, 6),
    (291, 6), (290, 6), (289, 6), (288, 6), (287, 6), (286, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At09_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At09 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 9, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 10 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At10 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (276, 3), (277, 3), (278, 3), (279, 3), (280, 3), (281, 3),
    (282, 3), (283, 3), (284, 3), (285, 3), (285, 6), (284, 6), (283, 6), (282, 6),
    (281, 6), (280, 6), (279, 6), (278, 6), (277, 6), (276, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At10_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At10 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 10, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 11 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At11 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (266, 3), (267, 3), (268, 3), (269, 3), (270, 3), (271, 3),
    (272, 3), (273, 3), (274, 3), (275, 3), (275, 6), (274, 6), (273, 6), (272, 6),
    (271, 6), (270, 6), (269, 6), (268, 6), (267, 6), (266, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At11_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At11 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 11, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 12 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At12 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (257, 3), (258, 3), (259, 3), (260, 3), (261, 3),
    (262, 3), (263, 3), (264, 3), (265, 3), (265, 6), (264, 6), (263, 6), (262, 6),
    (261, 6), (260, 6), (259, 6), (258, 6), (257, 6), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At12_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At12 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 12, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 13 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At13 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (248, 3), (249, 3), (250, 3), (251, 3), (252, 3),
    (253, 3), (254, 3), (255, 3), (256, 3), (256, 6), (255, 6), (254, 6), (253, 6),
    (252, 6), (251, 6), (250, 6), (249, 6), (248, 6), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At13_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At13 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 13, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 14 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At14 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (240, 3), (241, 3), (242, 3), (243, 3),
    (244, 3), (245, 3), (246, 3), (247, 3), (247, 6), (246, 6), (245, 6), (244, 6),
    (243, 6), (242, 6), (241, 6), (240, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At14_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At14 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 14, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 15 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At15 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (234, 3), (235, 3), (236, 3),
    (237, 3), (238, 3), (239, 3), (239, 6), (238, 6), (237, 6), (236, 6), (235, 6),
    (234, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At15_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At15 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 15, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 07 16 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup07At16 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (230, 3),
    (231, 3), (232, 3), (233, 3), (233, 6), (232, 6), (231, 6), (230, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup07At16_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (7, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup07At16 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (7, 16, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup07At16 k).2) =
          true :=
  by decide +kernel

end Freely290
