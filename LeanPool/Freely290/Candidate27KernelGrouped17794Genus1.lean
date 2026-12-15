/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Frames
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Q14
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Q31
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Q41
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Joint

/-! # Candidate 27 kernel grouped 17794 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped17794Genus1_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood
          candidate27KernelGrouped17794Genus1AcceptedResidues
          8897 (n : ℤ) =
        true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents (detSeventyFourFamilySources 0).toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 14) (q₁ := 31) (q₂ := 41) (by decide) (by decide)
      (by decide) (by decide)
      candidate27KernelGrouped17794Genus1AcceptedResidues
      (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
      candidate27KernelGrouped17794Genus1Frames candidate27KernelGrouped17794Genus1Gram
      candidate27KernelGrouped17794Genus1Factor14Classes
      candidate27KernelGrouped17794Genus1Factor31Classes
      candidate27KernelGrouped17794Genus1Factor41Classes
      candidate27KernelGrouped17794Genus1Q14Supports
      candidate27KernelGrouped17794Genus1Q31Supports
      candidate27KernelGrouped17794Genus1Q41Supports
      candidate27KernelGrouped17794Genus1Joint hg hn

end Freely290
