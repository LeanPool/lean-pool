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

theorem class_14_15387 :
    boundedSieve 434 1000 10 14 15387 = true := by decide +kernel

theorem class_10_28 :
    boundedSieve 434 1000 14 10 28 = true := by decide +kernel

theorem class_10_29 :
    boundedSieve 434 1000 14 10 29 = true := by decide +kernel

theorem class_10_30 :
    boundedSieve 434 1000 14 10 30 = true := by decide +kernel

end Collatz.Certificate
