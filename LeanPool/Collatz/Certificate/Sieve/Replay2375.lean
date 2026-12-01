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

theorem class_17_68607 :
    boundedSieve 434 1000 7 17 68607 = true := by decide +kernel

theorem class_17_35839 :
    boundedSieve 434 1000 7 17 35839 = true := by decide +kernel

end Collatz.Certificate
