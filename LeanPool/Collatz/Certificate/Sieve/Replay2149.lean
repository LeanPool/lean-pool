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

theorem class_17_130919 :
    boundedSieve 434 1000 7 17 130919 = true := by decide +kernel

theorem class_10_872 :
    boundedSieve 434 1000 14 10 872 = true := by decide +kernel

theorem class_10_873 :
    boundedSieve 434 1000 14 10 873 = true := by decide +kernel

theorem class_10_874 :
    boundedSieve 434 1000 14 10 874 = true := by decide +kernel

theorem class_10_875 :
    boundedSieve 434 1000 14 10 875 = true := by decide +kernel

theorem class_10_876 :
    boundedSieve 434 1000 14 10 876 = true := by decide +kernel

theorem class_10_877 :
    boundedSieve 434 1000 14 10 877 = true := by decide +kernel

theorem class_10_878 :
    boundedSieve 434 1000 14 10 878 = true := by decide +kernel

theorem class_12_879 :
    boundedSieve 434 1000 12 12 879 = true := by decide +kernel

end Collatz.Certificate
