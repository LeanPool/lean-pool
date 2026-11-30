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

theorem class_15_26855 :
    boundedSieve 434 1000 9 15 26855 = true := by decide +kernel

theorem class_13_6375 :
    boundedSieve 434 1000 11 13 6375 = true := by decide +kernel

theorem class_16_1255 :
    boundedSieve 434 1000 8 16 1255 = true := by decide +kernel

end Collatz.Certificate
