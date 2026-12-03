/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Frames
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Q10
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Q17
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Q29
public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1Joint

/-! # Candidate 27 kernel grouped 4930 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped4930Genus1_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood
          candidate27KernelGrouped4930Genus1AcceptedResidues
          2465 (n : ℤ) =
        true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents (detSeventyFourFamilySources 0).toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 10) (q₁ := 17) (q₂ := 29) (by decide) (by decide)
      (by decide) (by decide)
      candidate27KernelGrouped4930Genus1AcceptedResidues
      (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
      candidate27KernelGrouped4930Genus1Frames candidate27KernelGrouped4930Genus1Gram
      candidate27KernelGrouped4930Genus1Factor10Classes
      candidate27KernelGrouped4930Genus1Factor17Classes
      candidate27KernelGrouped4930Genus1Factor29Classes
      candidate27KernelGrouped4930Genus1Q10Supports
      candidate27KernelGrouped4930Genus1Q17Supports
      candidate27KernelGrouped4930Genus1Q29Supports
      candidate27KernelGrouped4930Genus1Joint hg hn

end Freely290
