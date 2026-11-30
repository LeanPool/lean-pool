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

theorem class_18_116507 :
    boundedSieve 434 1000 6 18 116507 = true := by decide +kernel

theorem class_18_247579 :
    boundedSieve 434 1000 6 18 247579 = true := by decide +kernel

end Collatz.Certificate
