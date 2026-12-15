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

theorem class_17_128223 :
    boundedSieve 434 1000 7 17 128223 = true := by decide +kernel

theorem class_12_3295 :
    boundedSieve 434 1000 12 12 3295 = true := by decide +kernel

theorem class_10_224 :
    boundedSieve 434 1000 14 10 224 = true := by decide +kernel

theorem class_10_225 :
    boundedSieve 434 1000 14 10 225 = true := by decide +kernel

theorem class_10_226 :
    boundedSieve 434 1000 14 10 226 = true := by decide +kernel

theorem class_10_227 :
    boundedSieve 434 1000 14 10 227 = true := by decide +kernel

theorem class_10_228 :
    boundedSieve 434 1000 14 10 228 = true := by decide +kernel

theorem class_10_229 :
    boundedSieve 434 1000 14 10 229 = true := by decide +kernel

theorem class_10_230 :
    boundedSieve 434 1000 14 10 230 = true := by decide +kernel

theorem class_12_231 :
    boundedSieve 434 1000 12 12 231 = true := by decide +kernel

theorem class_14_2279 :
    boundedSieve 434 1000 10 14 2279 = true := by decide +kernel

end Collatz.Certificate
