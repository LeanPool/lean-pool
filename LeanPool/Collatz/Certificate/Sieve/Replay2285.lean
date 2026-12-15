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

theorem class_14_15295 :
    boundedSieve 434 1000 10 14 15295 = true := by decide +kernel

theorem class_13_1983 :
    boundedSieve 434 1000 11 13 1983 = true := by decide +kernel

end Collatz.Certificate
