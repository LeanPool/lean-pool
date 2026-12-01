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

theorem class_15_32359 :
    boundedSieve 434 1000 9 15 32359 = true := by decide +kernel

theorem class_10_616 :
    boundedSieve 434 1000 14 10 616 = true := by decide +kernel

theorem class_10_617 :
    boundedSieve 434 1000 14 10 617 = true := by decide +kernel

theorem class_10_618 :
    boundedSieve 434 1000 14 10 618 = true := by decide +kernel

theorem class_10_619 :
    boundedSieve 434 1000 14 10 619 = true := by decide +kernel

theorem class_10_620 :
    boundedSieve 434 1000 14 10 620 = true := by decide +kernel

theorem class_10_621 :
    boundedSieve 434 1000 14 10 621 = true := by decide +kernel

theorem class_10_622 :
    boundedSieve 434 1000 14 10 622 = true := by decide +kernel

theorem class_13_623 :
    boundedSieve 434 1000 11 13 623 = true := by decide +kernel

end Collatz.Certificate
