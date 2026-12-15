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

theorem class_17_130287 :
    boundedSieve 434 1000 7 17 130287 = true := by decide +kernel

theorem class_10_240 :
    boundedSieve 434 1000 14 10 240 = true := by decide +kernel

theorem class_10_241 :
    boundedSieve 434 1000 14 10 241 = true := by decide +kernel

theorem class_10_242 :
    boundedSieve 434 1000 14 10 242 = true := by decide +kernel

theorem class_10_243 :
    boundedSieve 434 1000 14 10 243 = true := by decide +kernel

theorem class_10_244 :
    boundedSieve 434 1000 14 10 244 = true := by decide +kernel

theorem class_10_245 :
    boundedSieve 434 1000 14 10 245 = true := by decide +kernel

theorem class_10_246 :
    boundedSieve 434 1000 14 10 246 = true := by decide +kernel

theorem class_10_247 :
    boundedSieve 434 1000 14 10 247 = true := by decide +kernel

theorem class_10_248 :
    boundedSieve 434 1000 14 10 248 = true := by decide +kernel

theorem class_10_249 :
    boundedSieve 434 1000 14 10 249 = true := by decide +kernel

theorem class_10_250 :
    boundedSieve 434 1000 14 10 250 = true := by decide +kernel

end Collatz.Certificate
