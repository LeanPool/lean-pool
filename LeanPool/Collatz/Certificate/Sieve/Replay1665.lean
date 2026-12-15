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

theorem class_17_96959 :
    boundedSieve 434 1000 7 17 96959 = true := by decide +kernel

theorem class_16_64191 :
    boundedSieve 434 1000 8 16 64191 = true := by decide +kernel

theorem class_13_1727 :
    boundedSieve 434 1000 11 13 1727 = true := by decide +kernel

end Collatz.Certificate
