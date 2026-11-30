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

theorem class_16_48667 :
    boundedSieve 434 1000 8 16 48667 = true := by decide +kernel

theorem class_15_32283 :
    boundedSieve 434 1000 9 15 32283 = true := by decide +kernel

theorem class_10_540 :
    boundedSieve 434 1000 14 10 540 = true := by decide +kernel

theorem class_10_541 :
    boundedSieve 434 1000 14 10 541 = true := by decide +kernel

theorem class_10_542 :
    boundedSieve 434 1000 14 10 542 = true := by decide +kernel

theorem class_13_543 :
    boundedSieve 434 1000 11 13 543 = true := by decide +kernel

end Collatz.Certificate
