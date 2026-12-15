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

theorem class_14_12827 :
    boundedSieve 434 1000 10 14 12827 = true := by decide +kernel

theorem class_12_2587 :
    boundedSieve 434 1000 12 12 2587 = true := by decide +kernel

theorem class_13_1563 :
    boundedSieve 434 1000 11 13 1563 = true := by decide +kernel

theorem class_15_5659 :
    boundedSieve 434 1000 9 15 5659 = true := by decide +kernel

end Collatz.Certificate
