/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped168Genus1Q8
public import LeanPool.Freely290.Candidate27KernelParityGrouped168Genus1Q3
public import LeanPool.Freely290.Candidate27KernelParityGrouped168Genus1Q7
public import LeanPool.Freely290.Candidate27KernelParityGrouped168Genus1Joint

/-! # Candidate 27 kernel parity grouped 168 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelParityGrouped168Genus1_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood [3, 19, 27, 35, 59, 75, 83, 115, 131, 139, 147] 168 (n : ℤ) =
        true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents candidate27ParityMatrix.toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 8) (q₁ := 3) (q₂ := 7) (by decide) (by decide)
      (by decide) (by decide) [3, 19, 27, 35, 59, 75, 83, 115, 131, 139, 147]
      candidate27ParityMatrix (detSeventyFourFamilySources 1)
      candidate27KernelParityGrouped168Genus1Frames
      candidate27KernelParityGrouped168Genus1Gram
      candidate27KernelParityGrouped168Genus1Factor8Classes
      candidate27KernelParityGrouped168Genus1Factor3Classes
      candidate27KernelParityGrouped168Genus1Factor7Classes
      candidate27KernelParityGrouped168Genus1Q8Supports
      candidate27KernelParityGrouped168Genus1Q3Supports
      candidate27KernelParityGrouped168Genus1Q7Supports
      candidate27KernelParityGrouped168Genus1Joint hg hn

end Freely290
