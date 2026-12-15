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

theorem class_17_97531 :
    boundedSieve 434 1000 7 17 97531 = true := by decide +kernel

theorem class_16_64763 :
    boundedSieve 434 1000 8 16 64763 = true := by decide +kernel

theorem class_10_252 :
    boundedSieve 434 1000 14 10 252 = true := by decide +kernel

theorem class_10_253 :
    boundedSieve 434 1000 14 10 253 = true := by decide +kernel

theorem class_10_254 :
    boundedSieve 434 1000 14 10 254 = true := by decide +kernel

theorem class_13_255 :
    boundedSieve 434 1000 11 13 255 = true := by decide +kernel

end Collatz.Certificate
