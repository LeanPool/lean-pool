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

private theorem class_17_3175.subclass_20_3175 :
    boundedSieve 434 1000 4 20 3175 = true := by decide +kernel

private theorem class_17_3175.subclass_20_527463 :
    boundedSieve 434 1000 4 20 527463 = true := by decide +kernel

private theorem class_17_3175.subclass_20_265319 :
    boundedSieve 434 1000 4 20 265319 = true := by decide +kernel

private theorem class_17_3175.subclass_20_789607 :
    boundedSieve 434 1000 4 20 789607 = true := by decide +kernel

private theorem class_17_3175.subclass_20_134247 :
    boundedSieve 434 1000 4 20 134247 = true := by decide +kernel

private theorem class_17_3175.subclass_20_658535 :
    boundedSieve 434 1000 4 20 658535 = true := by decide +kernel

private theorem class_17_3175.subclass_20_396391 :
    boundedSieve 434 1000 4 20 396391 = true := by decide +kernel

private theorem class_17_3175.subclass_20_920679 :
    boundedSieve 434 1000 4 20 920679 = true := by decide +kernel

theorem class_17_3175 :
    boundedSieve 434 1000 7 17 3175 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 3175) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 3175) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 3175) ?_ ?_
        · exact class_17_3175.subclass_20_3175
        · exact class_17_3175.subclass_20_527463
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 265319) ?_ ?_
        · exact class_17_3175.subclass_20_265319
        · exact class_17_3175.subclass_20_789607
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 134247) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 134247) ?_ ?_
        · exact class_17_3175.subclass_20_134247
        · exact class_17_3175.subclass_20_658535
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 396391) ?_ ?_
        · exact class_17_3175.subclass_20_396391
        · exact class_17_3175.subclass_20_920679

end Collatz.Certificate
