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

theorem class_14_15515 :
    boundedSieve 434 1000 10 14 15515 = true := by decide +kernel

theorem class_10_156 :
    boundedSieve 434 1000 14 10 156 = true := by decide +kernel

theorem class_10_157 :
    boundedSieve 434 1000 14 10 157 = true := by decide +kernel

theorem class_10_158 :
    boundedSieve 434 1000 14 10 158 = true := by decide +kernel

theorem class_16_159 :
    boundedSieve 434 1000 8 16 159 = true := by decide +kernel

end Collatz.Certificate
