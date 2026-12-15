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

private theorem class_17_130919.subclass_20_130919 :
    boundedSieve 434 1000 4 20 130919 = true := by decide +kernel

private theorem class_17_130919.subclass_20_655207 :
    boundedSieve 434 1000 4 20 655207 = true := by decide +kernel

private theorem class_17_130919.subclass_20_393063 :
    boundedSieve 434 1000 4 20 393063 = true := by decide +kernel

private theorem class_17_130919.subclass_20_917351 :
    boundedSieve 434 1000 4 20 917351 = true := by decide +kernel

private theorem class_17_130919.subclass_20_261991 :
    boundedSieve 434 1000 4 20 261991 = true := by decide +kernel

private theorem class_17_130919.subclass_20_786279 :
    boundedSieve 434 1000 4 20 786279 = true := by decide +kernel

private theorem class_17_130919.subclass_20_524135 :
    boundedSieve 434 1000 4 20 524135 = true := by decide +kernel

private theorem class_17_130919.subclass_20_1048423 :
    boundedSieve 434 1000 4 20 1048423 = true := by decide +kernel

theorem class_17_130919 :
    boundedSieve 434 1000 7 17 130919 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 130919) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 130919) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 130919) ?_ ?_
        · exact class_17_130919.subclass_20_130919
        · exact class_17_130919.subclass_20_655207
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 393063) ?_ ?_
        · exact class_17_130919.subclass_20_393063
        · exact class_17_130919.subclass_20_917351
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 261991) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 261991) ?_ ?_
        · exact class_17_130919.subclass_20_261991
        · exact class_17_130919.subclass_20_786279
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 524135) ?_ ?_
        · exact class_17_130919.subclass_20_524135
        · exact class_17_130919.subclass_20_1048423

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
