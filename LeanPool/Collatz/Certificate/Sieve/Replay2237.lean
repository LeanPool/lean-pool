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

theorem class_15_27559 :
    boundedSieve 434 1000 9 15 27559 = true := by decide +kernel

theorem class_13_7079 :
    boundedSieve 434 1000 11 13 7079 = true := by decide +kernel

theorem class_17_1959 :
    boundedSieve 434 1000 7 17 1959 = true := by decide +kernel

end Collatz.Certificate
