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

theorem class_14_14383 :
    boundedSieve 434 1000 10 14 14383 = true := by decide +kernel

theorem class_13_1071 :
    boundedSieve 434 1000 11 13 1071 = true := by decide +kernel

theorem class_16_5167 :
    boundedSieve 434 1000 8 16 5167 = true := by decide +kernel

end Collatz.Certificate
