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

theorem class_14_15771 :
    boundedSieve 434 1000 10 14 15771 = true := by decide +kernel

theorem class_10_412 :
    boundedSieve 434 1000 14 10 412 = true := by decide +kernel

theorem class_10_413 :
    boundedSieve 434 1000 14 10 413 = true := by decide +kernel

theorem class_10_414 :
    boundedSieve 434 1000 14 10 414 = true := by decide +kernel

theorem class_14_415 :
    boundedSieve 434 1000 10 14 415 = true := by decide +kernel

end Collatz.Certificate
