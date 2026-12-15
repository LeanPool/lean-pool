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

theorem class_18_65535 :
    boundedSieve 434 1000 6 18 65535 = true := by decide +kernel

theorem class_18_196607 :
    boundedSieve 434 1000 6 18 196607 = true := by decide +kernel

end Collatz.Certificate
