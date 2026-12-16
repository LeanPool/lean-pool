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

private theorem class_17_12135.subclass_20_12135 :
    boundedSieve 434 1000 4 20 12135 = true := by decide +kernel

private theorem class_17_12135.subclass_20_536423 :
    boundedSieve 434 1000 4 20 536423 = true := by decide +kernel

private theorem class_17_12135.subclass_20_274279 :
    boundedSieve 434 1000 4 20 274279 = true := by decide +kernel

private theorem class_17_12135.subclass_20_798567 :
    boundedSieve 434 1000 4 20 798567 = true := by decide +kernel

private theorem class_17_12135.subclass_20_143207 :
    boundedSieve 434 1000 4 20 143207 = true := by decide +kernel

private theorem class_17_12135.subclass_20_667495 :
    boundedSieve 434 1000 4 20 667495 = true := by decide +kernel

private theorem class_17_12135.subclass_20_405351 :
    boundedSieve 434 1000 4 20 405351 = true := by decide +kernel

private theorem class_17_12135.subclass_20_929639 :
    boundedSieve 434 1000 4 20 929639 = true := by decide +kernel

theorem class_17_12135 :
    boundedSieve 434 1000 7 17 12135 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 12135) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 12135) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 12135) ?_ ?_
        · exact class_17_12135.subclass_20_12135
        · exact class_17_12135.subclass_20_536423
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 274279) ?_ ?_
        · exact class_17_12135.subclass_20_274279
        · exact class_17_12135.subclass_20_798567
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 143207) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 143207) ?_ ?_
        · exact class_17_12135.subclass_20_143207
        · exact class_17_12135.subclass_20_667495
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 405351) ?_ ?_
        · exact class_17_12135.subclass_20_405351
        · exact class_17_12135.subclass_20_929639

end Collatz.Certificate
