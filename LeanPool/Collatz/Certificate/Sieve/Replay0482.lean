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

theorem class_15_28863 :
    boundedSieve 434 1000 9 15 28863 = true := by decide +kernel

theorem class_12_2239 :
    boundedSieve 434 1000 12 12 2239 = true := by decide +kernel

theorem class_13_1215 :
    boundedSieve 434 1000 11 13 1215 = true := by decide +kernel

theorem class_14_5311 :
    boundedSieve 434 1000 10 14 5311 = true := by decide +kernel

end Collatz.Certificate
