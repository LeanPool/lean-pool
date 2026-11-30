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

theorem class_16_54655 :
    boundedSieve 434 1000 8 16 54655 = true := by decide +kernel

theorem class_14_13695 :
    boundedSieve 434 1000 10 14 13695 = true := by decide +kernel

theorem class_13_3455 :
    boundedSieve 434 1000 11 13 3455 = true := by decide +kernel

end Collatz.Certificate
