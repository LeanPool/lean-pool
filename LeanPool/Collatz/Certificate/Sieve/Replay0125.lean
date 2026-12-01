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

theorem class_14_14399 :
    boundedSieve 434 1000 10 14 14399 = true := by decide +kernel

theorem class_12_1087 :
    boundedSieve 434 1000 12 12 1087 = true := by decide +kernel

theorem class_13_3135 :
    boundedSieve 434 1000 11 13 3135 = true := by decide +kernel

theorem class_14_7231 :
    boundedSieve 434 1000 10 14 7231 = true := by decide +kernel

end Collatz.Certificate
