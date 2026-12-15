/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.BoundedSieve

/-! # Bounded descent for selected residue classes -/

public section

namespace Collatz.Certificate

theorem class_15_32415 :
    boundedSieve 434 1000 9 15 32415 = true := by decide +kernel

theorem class_10_672 :
    boundedSieve 434 1000 14 10 672 = true := by decide +kernel

theorem class_10_673 :
    boundedSieve 434 1000 14 10 673 = true := by decide +kernel

theorem class_10_674 :
    boundedSieve 434 1000 14 10 674 = true := by decide +kernel

theorem class_10_675 :
    boundedSieve 434 1000 14 10 675 = true := by decide +kernel

theorem class_10_676 :
    boundedSieve 434 1000 14 10 676 = true := by decide +kernel

theorem class_10_677 :
    boundedSieve 434 1000 14 10 677 = true := by decide +kernel

theorem class_10_678 :
    boundedSieve 434 1000 14 10 678 = true := by decide +kernel

theorem class_13_679 :
    boundedSieve 434 1000 11 13 679 = true := by decide +kernel

theorem class_15_4775 :
    boundedSieve 434 1000 9 15 4775 = true := by decide +kernel

end Collatz.Certificate
