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

theorem class_16_49147 :
    boundedSieve 434 1000 8 16 49147 = true := by decide +kernel

theorem class_15_32763 :
    boundedSieve 434 1000 9 15 32763 = true := by decide +kernel

theorem class_10_1020 :
    boundedSieve 434 1000 14 10 1020 = true := by decide +kernel

theorem class_10_1021 :
    boundedSieve 434 1000 14 10 1021 = true := by decide +kernel

theorem class_10_1022 :
    boundedSieve 434 1000 14 10 1022 = true := by decide +kernel

end Collatz.Certificate
