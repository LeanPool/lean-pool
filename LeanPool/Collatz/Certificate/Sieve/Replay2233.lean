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

theorem class_17_122783 :
    boundedSieve 434 1000 7 17 122783 = true := by decide +kernel

theorem class_14_16287 :
    boundedSieve 434 1000 10 14 16287 = true := by decide +kernel

theorem class_10_928 :
    boundedSieve 434 1000 14 10 928 = true := by decide +kernel

theorem class_10_929 :
    boundedSieve 434 1000 14 10 929 = true := by decide +kernel

theorem class_10_930 :
    boundedSieve 434 1000 14 10 930 = true := by decide +kernel

theorem class_10_931 :
    boundedSieve 434 1000 14 10 931 = true := by decide +kernel

theorem class_10_932 :
    boundedSieve 434 1000 14 10 932 = true := by decide +kernel

theorem class_10_933 :
    boundedSieve 434 1000 14 10 933 = true := by decide +kernel

theorem class_10_934 :
    boundedSieve 434 1000 14 10 934 = true := by decide +kernel

theorem class_12_935 :
    boundedSieve 434 1000 12 12 935 = true := by decide +kernel

end Collatz.Certificate
