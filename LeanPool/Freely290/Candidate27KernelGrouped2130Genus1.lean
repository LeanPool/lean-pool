/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1Frames
public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1Q5
public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1Q6
public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1Q71
public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1Joint

/-! # Candidate 27 kernel grouped 2130 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped2130Genus1_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood
          candidate27KernelGrouped2130Genus1AcceptedResidues
          1065 (n : ℤ) =
        true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents (detSeventyFourFamilySources 0).toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 5) (q₁ := 6) (q₂ := 71) (by decide) (by decide)
      (by decide) (by decide)
      candidate27KernelGrouped2130Genus1AcceptedResidues
      (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
      candidate27KernelGrouped2130Genus1Frames candidate27KernelGrouped2130Genus1Gram
      candidate27KernelGrouped2130Genus1Factor5Classes
      candidate27KernelGrouped2130Genus1Factor6Classes
      candidate27KernelGrouped2130Genus1Factor71Classes
      candidate27KernelGrouped2130Genus1Q5Supports
      candidate27KernelGrouped2130Genus1Q6Supports
      candidate27KernelGrouped2130Genus1Q71Supports
      candidate27KernelGrouped2130Genus1Joint hg hn

end Freely290
