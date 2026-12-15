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

theorem class_16_44123 :
    boundedSieve 434 1000 8 16 44123 = true := by decide +kernel

theorem class_15_27739 :
    boundedSieve 434 1000 9 15 27739 = true := by decide +kernel

theorem class_13_7259 :
    boundedSieve 434 1000 11 13 7259 = true := by decide +kernel

end Collatz.Certificate
