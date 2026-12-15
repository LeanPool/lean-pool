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

theorem class_15_18343 :
    boundedSieve 434 1000 9 15 18343 = true := by decide +kernel

theorem class_14_10151 :
    boundedSieve 434 1000 10 14 10151 = true := by decide +kernel

end Collatz.Certificate
