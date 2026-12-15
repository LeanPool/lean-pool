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

private theorem class_17_117919.subclass_20_117919 :
    boundedSieve 434 1000 4 20 117919 = true := by decide +kernel

private theorem class_17_117919.subclass_20_642207 :
    boundedSieve 434 1000 4 20 642207 = true := by decide +kernel

private theorem class_17_117919.subclass_20_380063 :
    boundedSieve 434 1000 4 20 380063 = true := by decide +kernel

private theorem class_17_117919.subclass_20_904351 :
    boundedSieve 434 1000 4 20 904351 = true := by decide +kernel

private theorem class_17_117919.subclass_20_248991 :
    boundedSieve 434 1000 4 20 248991 = true := by decide +kernel

private theorem class_17_117919.subclass_20_773279 :
    boundedSieve 434 1000 4 20 773279 = true := by decide +kernel

private theorem class_17_117919.subclass_20_511135 :
    boundedSieve 434 1000 4 20 511135 = true := by decide +kernel

private theorem class_17_117919.subclass_20_1035423 :
    boundedSieve 434 1000 4 20 1035423 = true := by decide +kernel

theorem class_17_117919 :
    boundedSieve 434 1000 7 17 117919 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 117919) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 117919) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 117919) ?_ ?_
        · exact class_17_117919.subclass_20_117919
        · exact class_17_117919.subclass_20_642207
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 380063) ?_ ?_
        · exact class_17_117919.subclass_20_380063
        · exact class_17_117919.subclass_20_904351
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 248991) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 248991) ?_ ?_
        · exact class_17_117919.subclass_20_248991
        · exact class_17_117919.subclass_20_773279
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 511135) ?_ ?_
        · exact class_17_117919.subclass_20_511135
        · exact class_17_117919.subclass_20_1035423

end Collatz.Certificate
