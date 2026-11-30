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

theorem class_14_16123 :
    boundedSieve 434 1000 10 14 16123 = true := by decide +kernel

theorem class_10_764 :
    boundedSieve 434 1000 14 10 764 = true := by decide +kernel

theorem class_10_765 :
    boundedSieve 434 1000 14 10 765 = true := by decide +kernel

theorem class_10_766 :
    boundedSieve 434 1000 14 10 766 = true := by decide +kernel

theorem class_15_767 :
    boundedSieve 434 1000 9 15 767 = true := by decide +kernel

end Collatz.Certificate
