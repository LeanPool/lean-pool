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

theorem class_15_24411 :
    boundedSieve 434 1000 9 15 24411 = true := by decide +kernel

theorem class_14_16219 :
    boundedSieve 434 1000 10 14 16219 = true := by decide +kernel

theorem class_10_860 :
    boundedSieve 434 1000 14 10 860 = true := by decide +kernel

theorem class_10_861 :
    boundedSieve 434 1000 14 10 861 = true := by decide +kernel

theorem class_10_862 :
    boundedSieve 434 1000 14 10 862 = true := by decide +kernel

theorem class_10_863 :
    boundedSieve 434 1000 14 10 863 = true := by decide +kernel

theorem class_10_864 :
    boundedSieve 434 1000 14 10 864 = true := by decide +kernel

theorem class_10_865 :
    boundedSieve 434 1000 14 10 865 = true := by decide +kernel

theorem class_10_866 :
    boundedSieve 434 1000 14 10 866 = true := by decide +kernel

theorem class_10_867 :
    boundedSieve 434 1000 14 10 867 = true := by decide +kernel

theorem class_10_868 :
    boundedSieve 434 1000 14 10 868 = true := by decide +kernel

theorem class_10_869 :
    boundedSieve 434 1000 14 10 869 = true := by decide +kernel

theorem class_10_870 :
    boundedSieve 434 1000 14 10 870 = true := by decide +kernel

end Collatz.Certificate
