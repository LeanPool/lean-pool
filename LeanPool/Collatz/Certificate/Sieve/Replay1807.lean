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

theorem class_13_5871 :
    boundedSieve 434 1000 11 13 5871 = true := by decide +kernel

theorem class_17_3823 :
    boundedSieve 434 1000 7 17 3823 = true := by decide +kernel

theorem class_17_69359 :
    boundedSieve 434 1000 7 17 69359 = true := by decide +kernel

end Collatz.Certificate
