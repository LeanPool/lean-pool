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

theorem class_16_61983 :
    boundedSieve 434 1000 8 16 61983 = true := by decide +kernel

theorem class_12_2591 :
    boundedSieve 434 1000 12 12 2591 = true := by decide +kernel

theorem class_13_1567 :
    boundedSieve 434 1000 11 13 1567 = true := by decide +kernel

theorem class_14_5663 :
    boundedSieve 434 1000 10 14 5663 = true := by decide +kernel

end Collatz.Certificate
