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

theorem class_10_829 :
    boundedSieve 434 1000 14 10 829 = true := by decide +kernel

theorem class_10_830 :
    boundedSieve 434 1000 14 10 830 = true := by decide +kernel

theorem class_14_831 :
    boundedSieve 434 1000 10 14 831 = true := by decide +kernel

end Collatz.Certificate
