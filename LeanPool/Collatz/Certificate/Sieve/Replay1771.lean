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

theorem class_17_61159 :
    boundedSieve 434 1000 7 17 61159 = true := by decide +kernel

theorem class_17_126695 :
    boundedSieve 434 1000 7 17 126695 = true := by decide +kernel

theorem class_13_7911 :
    boundedSieve 434 1000 11 13 7911 = true := by decide +kernel

theorem class_10_744 :
    boundedSieve 434 1000 14 10 744 = true := by decide +kernel

theorem class_10_745 :
    boundedSieve 434 1000 14 10 745 = true := by decide +kernel

theorem class_10_746 :
    boundedSieve 434 1000 14 10 746 = true := by decide +kernel

theorem class_10_747 :
    boundedSieve 434 1000 14 10 747 = true := by decide +kernel

theorem class_10_748 :
    boundedSieve 434 1000 14 10 748 = true := by decide +kernel

theorem class_10_749 :
    boundedSieve 434 1000 14 10 749 = true := by decide +kernel

theorem class_10_750 :
    boundedSieve 434 1000 14 10 750 = true := by decide +kernel

end Collatz.Certificate
