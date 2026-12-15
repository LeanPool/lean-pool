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

private theorem class_17_56319.subclass_20_56319 :
    boundedSieve 434 1000 4 20 56319 = true := by decide +kernel

private theorem class_17_56319.subclass_20_580607 :
    boundedSieve 434 1000 4 20 580607 = true := by decide +kernel

private theorem class_17_56319.subclass_20_318463 :
    boundedSieve 434 1000 4 20 318463 = true := by decide +kernel

private theorem class_17_56319.subclass_20_842751 :
    boundedSieve 434 1000 4 20 842751 = true := by decide +kernel

private theorem class_17_56319.subclass_20_187391 :
    boundedSieve 434 1000 4 20 187391 = true := by decide +kernel

private theorem class_17_56319.subclass_20_711679 :
    boundedSieve 434 1000 4 20 711679 = true := by decide +kernel

private theorem class_17_56319.subclass_20_449535 :
    boundedSieve 434 1000 4 20 449535 = true := by decide +kernel

private theorem class_17_56319.subclass_20_973823 :
    boundedSieve 434 1000 4 20 973823 = true := by decide +kernel

theorem class_17_56319 :
    boundedSieve 434 1000 7 17 56319 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 56319) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 56319) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 56319) ?_ ?_
        · exact class_17_56319.subclass_20_56319
        · exact class_17_56319.subclass_20_580607
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 318463) ?_ ?_
        · exact class_17_56319.subclass_20_318463
        · exact class_17_56319.subclass_20_842751
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 187391) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 187391) ?_ ?_
        · exact class_17_56319.subclass_20_187391
        · exact class_17_56319.subclass_20_711679
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 449535) ?_ ?_
        · exact class_17_56319.subclass_20_449535
        · exact class_17_56319.subclass_20_973823

end Collatz.Certificate
