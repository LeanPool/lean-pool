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

theorem class_18_61439 :
    boundedSieve 434 1000 6 18 61439 = true := by decide +kernel

theorem class_18_192511 :
    boundedSieve 434 1000 6 18 192511 = true := by decide +kernel

end Collatz.Certificate
