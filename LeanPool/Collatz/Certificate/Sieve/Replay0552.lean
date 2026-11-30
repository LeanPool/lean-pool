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

theorem class_16_44263 :
    boundedSieve 434 1000 8 16 44263 = true := by decide +kernel

theorem class_15_27879 :
    boundedSieve 434 1000 9 15 27879 = true := by decide +kernel

theorem class_13_7399 :
    boundedSieve 434 1000 11 13 7399 = true := by decide +kernel

theorem class_10_232 :
    boundedSieve 434 1000 14 10 232 = true := by decide +kernel

theorem class_10_233 :
    boundedSieve 434 1000 14 10 233 = true := by decide +kernel

theorem class_10_234 :
    boundedSieve 434 1000 14 10 234 = true := by decide +kernel

theorem class_10_235 :
    boundedSieve 434 1000 14 10 235 = true := by decide +kernel

theorem class_10_236 :
    boundedSieve 434 1000 14 10 236 = true := by decide +kernel

theorem class_10_237 :
    boundedSieve 434 1000 14 10 237 = true := by decide +kernel

theorem class_10_238 :
    boundedSieve 434 1000 14 10 238 = true := by decide +kernel

end Collatz.Certificate
