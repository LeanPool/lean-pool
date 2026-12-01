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

theorem class_16_65519 :
    boundedSieve 434 1000 8 16 65519 = true := by decide +kernel

theorem class_10_1008 :
    boundedSieve 434 1000 14 10 1008 = true := by decide +kernel

theorem class_10_1009 :
    boundedSieve 434 1000 14 10 1009 = true := by decide +kernel

theorem class_10_1010 :
    boundedSieve 434 1000 14 10 1010 = true := by decide +kernel

theorem class_10_1011 :
    boundedSieve 434 1000 14 10 1011 = true := by decide +kernel

theorem class_10_1012 :
    boundedSieve 434 1000 14 10 1012 = true := by decide +kernel

theorem class_10_1013 :
    boundedSieve 434 1000 14 10 1013 = true := by decide +kernel

theorem class_10_1014 :
    boundedSieve 434 1000 14 10 1014 = true := by decide +kernel

theorem class_10_1015 :
    boundedSieve 434 1000 14 10 1015 = true := by decide +kernel

theorem class_10_1016 :
    boundedSieve 434 1000 14 10 1016 = true := by decide +kernel

theorem class_10_1017 :
    boundedSieve 434 1000 14 10 1017 = true := by decide +kernel

theorem class_10_1018 :
    boundedSieve 434 1000 14 10 1018 = true := by decide +kernel

theorem class_12_1019 :
    boundedSieve 434 1000 12 12 1019 = true := by decide +kernel

theorem class_13_3067 :
    boundedSieve 434 1000 11 13 3067 = true := by decide +kernel

theorem class_14_7163 :
    boundedSieve 434 1000 10 14 7163 = true := by decide +kernel

end Collatz.Certificate
