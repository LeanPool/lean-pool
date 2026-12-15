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

theorem class_17_130151 :
    boundedSieve 434 1000 7 17 130151 = true := by decide +kernel

theorem class_10_104 :
    boundedSieve 434 1000 14 10 104 = true := by decide +kernel

theorem class_10_105 :
    boundedSieve 434 1000 14 10 105 = true := by decide +kernel

theorem class_10_106 :
    boundedSieve 434 1000 14 10 106 = true := by decide +kernel

theorem class_10_107 :
    boundedSieve 434 1000 14 10 107 = true := by decide +kernel

theorem class_10_108 :
    boundedSieve 434 1000 14 10 108 = true := by decide +kernel

theorem class_10_109 :
    boundedSieve 434 1000 14 10 109 = true := by decide +kernel

theorem class_10_110 :
    boundedSieve 434 1000 14 10 110 = true := by decide +kernel

end Collatz.Certificate
