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

theorem class_14_9703 :
    boundedSieve 434 1000 10 14 9703 = true := by decide +kernel

theorem class_13_5607 :
    boundedSieve 434 1000 11 13 5607 = true := by decide +kernel

theorem class_12_3559 :
    boundedSieve 434 1000 12 12 3559 = true := by decide +kernel

theorem class_10_488 :
    boundedSieve 434 1000 14 10 488 = true := by decide +kernel

theorem class_10_489 :
    boundedSieve 434 1000 14 10 489 = true := by decide +kernel

theorem class_10_490 :
    boundedSieve 434 1000 14 10 490 = true := by decide +kernel

theorem class_10_491 :
    boundedSieve 434 1000 14 10 491 = true := by decide +kernel

theorem class_10_492 :
    boundedSieve 434 1000 14 10 492 = true := by decide +kernel

theorem class_10_493 :
    boundedSieve 434 1000 14 10 493 = true := by decide +kernel

theorem class_10_494 :
    boundedSieve 434 1000 14 10 494 = true := by decide +kernel

end Collatz.Certificate
