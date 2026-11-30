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

theorem class_16_65263 :
    boundedSieve 434 1000 8 16 65263 = true := by decide +kernel

theorem class_10_752 :
    boundedSieve 434 1000 14 10 752 = true := by decide +kernel

theorem class_10_753 :
    boundedSieve 434 1000 14 10 753 = true := by decide +kernel

theorem class_10_754 :
    boundedSieve 434 1000 14 10 754 = true := by decide +kernel

theorem class_10_755 :
    boundedSieve 434 1000 14 10 755 = true := by decide +kernel

theorem class_10_756 :
    boundedSieve 434 1000 14 10 756 = true := by decide +kernel

theorem class_10_757 :
    boundedSieve 434 1000 14 10 757 = true := by decide +kernel

theorem class_10_758 :
    boundedSieve 434 1000 14 10 758 = true := by decide +kernel

theorem class_10_759 :
    boundedSieve 434 1000 14 10 759 = true := by decide +kernel

theorem class_10_760 :
    boundedSieve 434 1000 14 10 760 = true := by decide +kernel

theorem class_10_761 :
    boundedSieve 434 1000 14 10 761 = true := by decide +kernel

theorem class_10_762 :
    boundedSieve 434 1000 14 10 762 = true := by decide +kernel

end Collatz.Certificate
