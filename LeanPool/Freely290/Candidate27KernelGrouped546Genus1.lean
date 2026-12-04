/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped546Genus1Q6
public import LeanPool.Freely290.Candidate27KernelGrouped546Genus1Q7
public import LeanPool.Freely290.Candidate27KernelGrouped546Genus1Q13
public import LeanPool.Freely290.Candidate27KernelGrouped546Genus1Joint

/-! # Candidate 27 kernel grouped 546 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped546Genus1_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood
          [0, 2, 5, 6, 8, 11, 19, 20, 21, 24, 26, 31, 32, 33, 34, 41, 44, 45, 47, 50, 54,
            59, 63, 71, 73, 76, 80, 83, 84, 86, 89, 96, 97, 98, 104, 110, 111, 115, 117,
            119, 122, 124, 125, 128, 132, 136, 137, 138, 143, 145, 149, 150, 158, 161,
            164, 167, 171, 174, 176, 180, 182, 187, 188, 189, 195, 197, 200, 201, 202,
            203, 206, 210, 213, 215, 216, 223, 227, 229, 234, 236, 239, 241, 242, 245,
            252, 254, 255, 258, 262, 265, 266, 271]
          273 (n : ℤ) =
        true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents (detSeventyFourFamilySources 0).toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 6) (q₁ := 7) (q₂ := 13) (by decide) (by decide)
      (by decide) (by decide)
      [0, 2, 5, 6, 8, 11, 19, 20, 21, 24, 26, 31, 32, 33, 34, 41, 44, 45, 47, 50, 54, 59,
        63, 71, 73, 76, 80, 83, 84, 86, 89, 96, 97, 98, 104, 110, 111, 115, 117, 119, 122,
        124, 125, 128, 132, 136, 137, 138, 143, 145, 149, 150, 158, 161, 164, 167, 171,
        174, 176, 180, 182, 187, 188, 189, 195, 197, 200, 201, 202, 203, 206, 210, 213,
        215, 216, 223, 227, 229, 234, 236, 239, 241, 242, 245, 252, 254, 255, 258, 262,
        265, 266, 271]
      (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
      candidate27KernelGrouped546Genus1Frames candidate27KernelGrouped546Genus1Gram
      candidate27KernelGrouped546Genus1Factor6Classes
      candidate27KernelGrouped546Genus1Factor7Classes
      candidate27KernelGrouped546Genus1Factor13Classes
      candidate27KernelGrouped546Genus1Q6Supports
      candidate27KernelGrouped546Genus1Q7Supports
      candidate27KernelGrouped546Genus1Q13Supports candidate27KernelGrouped546Genus1Joint
      hg hn

end Freely290
