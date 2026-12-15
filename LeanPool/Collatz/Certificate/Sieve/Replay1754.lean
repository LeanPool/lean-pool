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

private theorem class_17_31463.subclass_20_31463 :
    boundedSieve 434 1000 4 20 31463 = true := by decide +kernel

private theorem class_17_31463.subclass_20_555751 :
    boundedSieve 434 1000 4 20 555751 = true := by decide +kernel

private theorem class_17_31463.subclass_20_293607 :
    boundedSieve 434 1000 4 20 293607 = true := by decide +kernel

private theorem class_17_31463.subclass_20_817895 :
    boundedSieve 434 1000 4 20 817895 = true := by decide +kernel

private theorem class_17_31463.subclass_20_162535 :
    boundedSieve 434 1000 4 20 162535 = true := by decide +kernel

private theorem class_17_31463.subclass_20_686823 :
    boundedSieve 434 1000 4 20 686823 = true := by decide +kernel

private theorem class_17_31463.subclass_20_424679 :
    boundedSieve 434 1000 4 20 424679 = true := by decide +kernel

private theorem class_17_31463.subclass_20_948967 :
    boundedSieve 434 1000 4 20 948967 = true := by decide +kernel

theorem class_17_31463 :
    boundedSieve 434 1000 7 17 31463 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 31463) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 31463) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 31463) ?_ ?_
        · exact class_17_31463.subclass_20_31463
        · exact class_17_31463.subclass_20_555751
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 293607) ?_ ?_
        · exact class_17_31463.subclass_20_293607
        · exact class_17_31463.subclass_20_817895
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 162535) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 162535) ?_ ?_
        · exact class_17_31463.subclass_20_162535
        · exact class_17_31463.subclass_20_686823
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 424679) ?_ ?_
        · exact class_17_31463.subclass_20_424679
        · exact class_17_31463.subclass_20_948967

end Collatz.Certificate
