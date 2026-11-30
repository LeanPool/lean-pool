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

theorem class_16_59995 :
    boundedSieve 434 1000 8 16 59995 = true := by decide +kernel

theorem class_13_6747 :
    boundedSieve 434 1000 11 13 6747 = true := by decide +kernel

theorem class_14_1627 :
    boundedSieve 434 1000 10 14 1627 = true := by decide +kernel

end Collatz.Certificate
