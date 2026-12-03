/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Frames
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Q13
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Q14
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Q29
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Joint

/-! # Candidate 27 kernel grouped 5278 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped5278Genus1_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood
          candidate27KernelGrouped5278Genus1AcceptedResidues
          2639 (n : ℤ) =
        true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents (detSeventyFourFamilySources 0).toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 13) (q₁ := 14) (q₂ := 29) (by decide) (by decide)
      (by decide) (by decide)
      candidate27KernelGrouped5278Genus1AcceptedResidues
      (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
      candidate27KernelGrouped5278Genus1Frames candidate27KernelGrouped5278Genus1Gram
      candidate27KernelGrouped5278Genus1Factor13Classes
      candidate27KernelGrouped5278Genus1Factor14Classes
      candidate27KernelGrouped5278Genus1Factor29Classes
      candidate27KernelGrouped5278Genus1Q13Supports
      candidate27KernelGrouped5278Genus1Q14Supports
      candidate27KernelGrouped5278Genus1Q29Supports
      candidate27KernelGrouped5278Genus1Joint hg hn

end Freely290
