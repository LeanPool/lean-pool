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

theorem class_16_62555 :
    boundedSieve 434 1000 8 16 62555 = true := by decide +kernel

theorem class_14_3163 :
    boundedSieve 434 1000 10 14 3163 = true := by decide +kernel

end Collatz.Certificate
