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

private theorem class_17_127295.subclass_20_127295 :
    boundedSieve 434 1000 4 20 127295 = true := by decide +kernel

private theorem class_17_127295.subclass_20_651583 :
    boundedSieve 434 1000 4 20 651583 = true := by decide +kernel

private theorem class_17_127295.subclass_20_389439 :
    boundedSieve 434 1000 4 20 389439 = true := by decide +kernel

private theorem class_17_127295.subclass_20_913727 :
    boundedSieve 434 1000 4 20 913727 = true := by decide +kernel

private theorem class_17_127295.subclass_20_258367 :
    boundedSieve 434 1000 4 20 258367 = true := by decide +kernel

private theorem class_17_127295.subclass_20_782655 :
    boundedSieve 434 1000 4 20 782655 = true := by decide +kernel

private theorem class_17_127295.subclass_20_520511 :
    boundedSieve 434 1000 4 20 520511 = true := by decide +kernel

private theorem class_17_127295.subclass_20_1044799 :
    boundedSieve 434 1000 4 20 1044799 = true := by decide +kernel

theorem class_17_127295 :
    boundedSieve 434 1000 7 17 127295 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 127295) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 127295) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 127295) ?_ ?_
        · exact class_17_127295.subclass_20_127295
        · exact class_17_127295.subclass_20_651583
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 389439) ?_ ?_
        · exact class_17_127295.subclass_20_389439
        · exact class_17_127295.subclass_20_913727
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 258367) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 258367) ?_ ?_
        · exact class_17_127295.subclass_20_258367
        · exact class_17_127295.subclass_20_782655
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 520511) ?_ ?_
        · exact class_17_127295.subclass_20_520511
        · exact class_17_127295.subclass_20_1044799

end Collatz.Certificate
