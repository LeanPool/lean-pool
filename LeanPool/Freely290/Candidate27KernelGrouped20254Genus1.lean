/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Frames
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Q19
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Q26
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Q41
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Joint

/-! # Candidate 27 kernel grouped 20254 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped20254Genus1_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood
          candidate27KernelGrouped20254Genus1AcceptedResidues
          10127 (n : ℤ) =
        true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents (detSeventyFourFamilySources 0).toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 19) (q₁ := 26) (q₂ := 41) (by decide) (by decide)
      (by decide) (by decide)
      candidate27KernelGrouped20254Genus1AcceptedResidues
      (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
      candidate27KernelGrouped20254Genus1Frames candidate27KernelGrouped20254Genus1Gram
      candidate27KernelGrouped20254Genus1Factor19Classes
      candidate27KernelGrouped20254Genus1Factor26Classes
      candidate27KernelGrouped20254Genus1Factor41Classes
      candidate27KernelGrouped20254Genus1Q19Supports
      candidate27KernelGrouped20254Genus1Q26Supports
      candidate27KernelGrouped20254Genus1Q41Supports
      candidate27KernelGrouped20254Genus1Joint hg hn

end Freely290
