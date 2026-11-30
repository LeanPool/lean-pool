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

theorem class_14_16027 :
    boundedSieve 434 1000 10 14 16027 = true := by decide +kernel

theorem class_10_668 :
    boundedSieve 434 1000 14 10 668 = true := by decide +kernel

theorem class_10_669 :
    boundedSieve 434 1000 14 10 669 = true := by decide +kernel

theorem class_10_670 :
    boundedSieve 434 1000 14 10 670 = true := by decide +kernel

end Collatz.Certificate
