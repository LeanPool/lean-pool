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

theorem class_15_31483 :
    boundedSieve 434 1000 9 15 31483 = true := by decide +kernel

theorem class_12_1787 :
    boundedSieve 434 1000 12 12 1787 = true := by decide +kernel

theorem class_13_3835 :
    boundedSieve 434 1000 11 13 3835 = true := by decide +kernel

end Collatz.Certificate
