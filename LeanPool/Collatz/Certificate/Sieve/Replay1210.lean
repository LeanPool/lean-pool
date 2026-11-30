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

theorem class_14_9711 :
    boundedSieve 434 1000 10 14 9711 = true := by decide +kernel

theorem class_13_5615 :
    boundedSieve 434 1000 11 13 5615 = true := by decide +kernel

end Collatz.Certificate
