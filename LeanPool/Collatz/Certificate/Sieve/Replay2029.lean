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

theorem class_17_129855 :
    boundedSieve 434 1000 7 17 129855 = true := by decide +kernel

theorem class_12_1855 :
    boundedSieve 434 1000 12 12 1855 = true := by decide +kernel

theorem class_13_3903 :
    boundedSieve 434 1000 11 13 3903 = true := by decide +kernel

theorem class_17_7999 :
    boundedSieve 434 1000 7 17 7999 = true := by decide +kernel

end Collatz.Certificate
