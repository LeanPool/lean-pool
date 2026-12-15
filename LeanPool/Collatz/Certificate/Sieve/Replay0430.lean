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

theorem class_16_64671 :
    boundedSieve 434 1000 8 16 64671 = true := by decide +kernel

theorem class_10_160 :
    boundedSieve 434 1000 14 10 160 = true := by decide +kernel

theorem class_10_161 :
    boundedSieve 434 1000 14 10 161 = true := by decide +kernel

theorem class_10_162 :
    boundedSieve 434 1000 14 10 162 = true := by decide +kernel

theorem class_10_163 :
    boundedSieve 434 1000 14 10 163 = true := by decide +kernel

theorem class_10_164 :
    boundedSieve 434 1000 14 10 164 = true := by decide +kernel

theorem class_10_165 :
    boundedSieve 434 1000 14 10 165 = true := by decide +kernel

theorem class_10_166 :
    boundedSieve 434 1000 14 10 166 = true := by decide +kernel

end Collatz.Certificate
