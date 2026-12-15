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

theorem class_14_9119 :
    boundedSieve 434 1000 10 14 9119 = true := by decide +kernel

theorem class_13_5023 :
    boundedSieve 434 1000 11 13 5023 = true := by decide +kernel

theorem class_12_2975 :
    boundedSieve 434 1000 12 12 2975 = true := by decide +kernel

end Collatz.Certificate
