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

theorem class_17_11039 :
    boundedSieve 434 1000 7 17 11039 = true := by decide +kernel

theorem class_17_76575 :
    boundedSieve 434 1000 7 17 76575 = true := by decide +kernel

end Collatz.Certificate
