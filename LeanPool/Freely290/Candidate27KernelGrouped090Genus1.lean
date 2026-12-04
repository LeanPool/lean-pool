/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped090Genus1Q2
public import LeanPool.Freely290.Candidate27KernelGrouped090Genus1Q9
public import LeanPool.Freely290.Candidate27KernelGrouped090Genus1Q5
public import LeanPool.Freely290.Candidate27KernelGrouped090Genus1Joint

/-! # Candidate 27 kernel grouped 090 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped090Genus1_represents {n : ℕ}
    (hg : PrimeCosetLocalGood [0, 2, 8, 9, 17, 18, 23, 27, 32, 36, 38] 45 (n : ℤ) = true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents (detSeventyFourFamilySources 0).toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 2) (q₁ := 9) (q₂ := 5) (by decide) (by decide)
      (by decide) (by decide) [0, 2, 8, 9, 17, 18, 23, 27, 32, 36, 38]
      (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
      candidate27KernelGrouped090Genus1Frames candidate27KernelGrouped090Genus1Gram
      candidate27KernelGrouped090Genus1Factor2Classes
      candidate27KernelGrouped090Genus1Factor9Classes
      candidate27KernelGrouped090Genus1Factor5Classes
      candidate27KernelGrouped090Genus1Q2Supports
      candidate27KernelGrouped090Genus1Q9Supports
      candidate27KernelGrouped090Genus1Q5Supports candidate27KernelGrouped090Genus1Joint
      hg hn

end Freely290
