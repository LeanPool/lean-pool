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

theorem class_14_13927 :
    boundedSieve 434 1000 10 14 13927 = true := by decide +kernel

theorem class_13_3687 :
    boundedSieve 434 1000 11 13 3687 = true := by decide +kernel

theorem class_14_7783 :
    boundedSieve 434 1000 10 14 7783 = true := by decide +kernel

end Collatz.Certificate
