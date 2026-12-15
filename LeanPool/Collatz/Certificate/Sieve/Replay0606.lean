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

private theorem class_17_46319.subclass_20_46319 :
    boundedSieve 434 1000 4 20 46319 = true := by decide +kernel

private theorem class_17_46319.subclass_20_570607 :
    boundedSieve 434 1000 4 20 570607 = true := by decide +kernel

private theorem class_17_46319.subclass_20_308463 :
    boundedSieve 434 1000 4 20 308463 = true := by decide +kernel

private theorem class_17_46319.subclass_20_832751 :
    boundedSieve 434 1000 4 20 832751 = true := by decide +kernel

private theorem class_17_46319.subclass_20_177391 :
    boundedSieve 434 1000 4 20 177391 = true := by decide +kernel

private theorem class_17_46319.subclass_20_701679 :
    boundedSieve 434 1000 4 20 701679 = true := by decide +kernel

private theorem class_17_46319.subclass_20_439535 :
    boundedSieve 434 1000 4 20 439535 = true := by decide +kernel

private theorem class_17_46319.subclass_20_963823 :
    boundedSieve 434 1000 4 20 963823 = true := by decide +kernel

theorem class_17_46319 :
    boundedSieve 434 1000 7 17 46319 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 46319) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 46319) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 46319) ?_ ?_
        · exact class_17_46319.subclass_20_46319
        · exact class_17_46319.subclass_20_570607
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 308463) ?_ ?_
        · exact class_17_46319.subclass_20_308463
        · exact class_17_46319.subclass_20_832751
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 177391) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 177391) ?_ ?_
        · exact class_17_46319.subclass_20_177391
        · exact class_17_46319.subclass_20_701679
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 439535) ?_ ?_
        · exact class_17_46319.subclass_20_439535
        · exact class_17_46319.subclass_20_963823

end Collatz.Certificate
