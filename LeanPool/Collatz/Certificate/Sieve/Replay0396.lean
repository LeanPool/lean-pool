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

theorem class_18_63647 :
    boundedSieve 434 1000 6 18 63647 = true := by decide +kernel

theorem class_18_194719 :
    boundedSieve 434 1000 6 18 194719 = true := by decide +kernel

end Collatz.Certificate
