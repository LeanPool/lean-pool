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

theorem class_17_130111 :
    boundedSieve 434 1000 7 17 130111 = true := by decide +kernel

theorem class_10_64 :
    boundedSieve 434 1000 14 10 64 = true := by decide +kernel

theorem class_10_65 :
    boundedSieve 434 1000 14 10 65 = true := by decide +kernel

theorem class_10_66 :
    boundedSieve 434 1000 14 10 66 = true := by decide +kernel

theorem class_10_67 :
    boundedSieve 434 1000 14 10 67 = true := by decide +kernel

theorem class_10_68 :
    boundedSieve 434 1000 14 10 68 = true := by decide +kernel

theorem class_10_69 :
    boundedSieve 434 1000 14 10 69 = true := by decide +kernel

theorem class_10_70 :
    boundedSieve 434 1000 14 10 70 = true := by decide +kernel

end Collatz.Certificate
