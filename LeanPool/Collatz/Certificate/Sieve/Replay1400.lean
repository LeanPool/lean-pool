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

theorem class_17_58971 :
    boundedSieve 434 1000 7 17 58971 = true := by decide +kernel

theorem class_17_124507 :
    boundedSieve 434 1000 7 17 124507 = true := by decide +kernel

theorem class_13_5723 :
    boundedSieve 434 1000 11 13 5723 = true := by decide +kernel

theorem class_12_3675 :
    boundedSieve 434 1000 12 12 3675 = true := by decide +kernel

theorem class_10_604 :
    boundedSieve 434 1000 14 10 604 = true := by decide +kernel

theorem class_10_605 :
    boundedSieve 434 1000 14 10 605 = true := by decide +kernel

theorem class_10_606 :
    boundedSieve 434 1000 14 10 606 = true := by decide +kernel

theorem class_10_607 :
    boundedSieve 434 1000 14 10 607 = true := by decide +kernel

theorem class_10_608 :
    boundedSieve 434 1000 14 10 608 = true := by decide +kernel

theorem class_10_609 :
    boundedSieve 434 1000 14 10 609 = true := by decide +kernel

theorem class_10_610 :
    boundedSieve 434 1000 14 10 610 = true := by decide +kernel

theorem class_10_611 :
    boundedSieve 434 1000 14 10 611 = true := by decide +kernel

theorem class_10_612 :
    boundedSieve 434 1000 14 10 612 = true := by decide +kernel

theorem class_10_613 :
    boundedSieve 434 1000 14 10 613 = true := by decide +kernel

theorem class_10_614 :
    boundedSieve 434 1000 14 10 614 = true := by decide +kernel

theorem class_12_615 :
    boundedSieve 434 1000 12 12 615 = true := by decide +kernel

theorem class_13_2663 :
    boundedSieve 434 1000 11 13 2663 = true := by decide +kernel

end Collatz.Certificate
