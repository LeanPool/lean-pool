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

theorem class_17_94235 :
    boundedSieve 434 1000 7 17 94235 = true := by decide +kernel

theorem class_16_61467 :
    boundedSieve 434 1000 8 16 61467 = true := by decide +kernel

theorem class_13_2075 :
    boundedSieve 434 1000 11 13 2075 = true := by decide +kernel

end Collatz.Certificate
