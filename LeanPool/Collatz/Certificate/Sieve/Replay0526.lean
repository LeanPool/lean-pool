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

theorem class_14_12511 :
    boundedSieve 434 1000 10 14 12511 = true := by decide +kernel

theorem class_13_2271 :
    boundedSieve 434 1000 11 13 2271 = true := by decide +kernel

theorem class_14_6367 :
    boundedSieve 434 1000 10 14 6367 = true := by decide +kernel

end Collatz.Certificate
