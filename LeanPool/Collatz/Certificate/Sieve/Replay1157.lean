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

theorem class_14_15839 :
    boundedSieve 434 1000 10 14 15839 = true := by decide +kernel

theorem class_10_480 :
    boundedSieve 434 1000 14 10 480 = true := by decide +kernel

theorem class_10_481 :
    boundedSieve 434 1000 14 10 481 = true := by decide +kernel

theorem class_10_482 :
    boundedSieve 434 1000 14 10 482 = true := by decide +kernel

theorem class_10_483 :
    boundedSieve 434 1000 14 10 483 = true := by decide +kernel

theorem class_10_484 :
    boundedSieve 434 1000 14 10 484 = true := by decide +kernel

theorem class_10_485 :
    boundedSieve 434 1000 14 10 485 = true := by decide +kernel

theorem class_10_486 :
    boundedSieve 434 1000 14 10 486 = true := by decide +kernel

end Collatz.Certificate
