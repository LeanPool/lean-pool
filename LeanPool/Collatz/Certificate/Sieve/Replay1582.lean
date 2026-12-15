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

theorem class_15_27295 :
    boundedSieve 434 1000 9 15 27295 = true := by decide +kernel

theorem class_13_6815 :
    boundedSieve 434 1000 11 13 6815 = true := by decide +kernel

end Collatz.Certificate
