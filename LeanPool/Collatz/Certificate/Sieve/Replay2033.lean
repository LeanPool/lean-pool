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

theorem class_14_16191 :
    boundedSieve 434 1000 10 14 16191 = true := by decide +kernel

theorem class_10_832 :
    boundedSieve 434 1000 14 10 832 = true := by decide +kernel

theorem class_10_833 :
    boundedSieve 434 1000 14 10 833 = true := by decide +kernel

theorem class_10_834 :
    boundedSieve 434 1000 14 10 834 = true := by decide +kernel

theorem class_10_835 :
    boundedSieve 434 1000 14 10 835 = true := by decide +kernel

theorem class_10_836 :
    boundedSieve 434 1000 14 10 836 = true := by decide +kernel

theorem class_10_837 :
    boundedSieve 434 1000 14 10 837 = true := by decide +kernel

theorem class_10_838 :
    boundedSieve 434 1000 14 10 838 = true := by decide +kernel

end Collatz.Certificate
