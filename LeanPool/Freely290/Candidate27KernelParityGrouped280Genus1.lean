/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped280Genus1Q8
public import LeanPool.Freely290.Candidate27KernelParityGrouped280Genus1Q5
public import LeanPool.Freely290.Candidate27KernelParityGrouped280Genus1Q7
public import LeanPool.Freely290.Candidate27KernelParityGrouped280Genus1Joint

/-! # Candidate 27 kernel parity grouped 280 genus 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelParityGrouped280Genus1_represents {n : ℕ}
    (hg :
      PrimeCosetLocalGood
          [3, 19, 27, 35, 43, 59, 67, 75, 83, 107, 115, 123, 131, 139, 147, 163, 171, 187,
            195, 203, 227, 243, 251, 267]
          280 (n : ℤ) =
        true)
    (hn : Represents (detSeventyFourFamilySources 1).toQuadraticForm' n) :
    Represents candidate27ParityMatrix.toQuadraticForm' n := by
  apply
    groupedCoset_represents (q₀ := 8) (q₁ := 5) (q₂ := 7) (by decide) (by decide)
      (by decide) (by decide)
      [3, 19, 27, 35, 43, 59, 67, 75, 83, 107, 115, 123, 131, 139, 147, 163, 171, 187,
        195, 203, 227, 243, 251, 267]
      candidate27ParityMatrix (detSeventyFourFamilySources 1)
      candidate27KernelParityGrouped280Genus1Frames
      candidate27KernelParityGrouped280Genus1Gram
      candidate27KernelParityGrouped280Genus1Factor8Classes
      candidate27KernelParityGrouped280Genus1Factor5Classes
      candidate27KernelParityGrouped280Genus1Factor7Classes
      candidate27KernelParityGrouped280Genus1Q8Supports
      candidate27KernelParityGrouped280Genus1Q5Supports
      candidate27KernelParityGrouped280Genus1Q7Supports
      candidate27KernelParityGrouped280Genus1Joint hg hn

end Freely290
