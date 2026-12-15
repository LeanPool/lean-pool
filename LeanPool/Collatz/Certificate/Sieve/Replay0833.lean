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

theorem class_15_32063 :
    boundedSieve 434 1000 9 15 32063 = true := by decide +kernel

theorem class_10_320 :
    boundedSieve 434 1000 14 10 320 = true := by decide +kernel

theorem class_10_321 :
    boundedSieve 434 1000 14 10 321 = true := by decide +kernel

theorem class_10_322 :
    boundedSieve 434 1000 14 10 322 = true := by decide +kernel

theorem class_10_323 :
    boundedSieve 434 1000 14 10 323 = true := by decide +kernel

theorem class_10_324 :
    boundedSieve 434 1000 14 10 324 = true := by decide +kernel

theorem class_10_325 :
    boundedSieve 434 1000 14 10 325 = true := by decide +kernel

theorem class_10_326 :
    boundedSieve 434 1000 14 10 326 = true := by decide +kernel

theorem class_17_327 :
    boundedSieve 434 1000 7 17 327 = true := by decide +kernel

end Collatz.Certificate
