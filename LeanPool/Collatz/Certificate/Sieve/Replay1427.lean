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

theorem class_16_55919 :
    boundedSieve 434 1000 8 16 55919 = true := by decide +kernel

theorem class_16_14959 :
    boundedSieve 434 1000 8 16 14959 = true := by decide +kernel

end Collatz.Certificate
