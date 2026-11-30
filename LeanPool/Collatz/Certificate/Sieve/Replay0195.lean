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

theorem class_10_92 :
    boundedSieve 434 1000 14 10 92 = true := by decide +kernel

theorem class_10_93 :
    boundedSieve 434 1000 14 10 93 = true := by decide +kernel

theorem class_10_94 :
    boundedSieve 434 1000 14 10 94 = true := by decide +kernel

theorem class_10_95 :
    boundedSieve 434 1000 14 10 95 = true := by decide +kernel

theorem class_10_96 :
    boundedSieve 434 1000 14 10 96 = true := by decide +kernel

theorem class_10_97 :
    boundedSieve 434 1000 14 10 97 = true := by decide +kernel

theorem class_10_98 :
    boundedSieve 434 1000 14 10 98 = true := by decide +kernel

theorem class_10_99 :
    boundedSieve 434 1000 14 10 99 = true := by decide +kernel

theorem class_10_100 :
    boundedSieve 434 1000 14 10 100 = true := by decide +kernel

theorem class_10_101 :
    boundedSieve 434 1000 14 10 101 = true := by decide +kernel

theorem class_10_102 :
    boundedSieve 434 1000 14 10 102 = true := by decide +kernel

theorem class_16_103 :
    boundedSieve 434 1000 8 16 103 = true := by decide +kernel

theorem class_17_32871 :
    boundedSieve 434 1000 7 17 32871 = true := by decide +kernel

end Collatz.Certificate
