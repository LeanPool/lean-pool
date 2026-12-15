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

theorem class_10_926 :
    boundedSieve 434 1000 14 10 926 = true := by decide +kernel

theorem class_17_927 :
    boundedSieve 434 1000 7 17 927 = true := by decide +kernel

theorem class_17_66463 :
    boundedSieve 434 1000 7 17 66463 = true := by decide +kernel

end Collatz.Certificate
