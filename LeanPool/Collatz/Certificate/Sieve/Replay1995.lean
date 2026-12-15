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

theorem class_17_130843 :
    boundedSieve 434 1000 7 17 130843 = true := by decide +kernel

theorem class_10_796 :
    boundedSieve 434 1000 14 10 796 = true := by decide +kernel

theorem class_10_797 :
    boundedSieve 434 1000 14 10 797 = true := by decide +kernel

theorem class_10_798 :
    boundedSieve 434 1000 14 10 798 = true := by decide +kernel

theorem class_13_799 :
    boundedSieve 434 1000 11 13 799 = true := by decide +kernel

end Collatz.Certificate
