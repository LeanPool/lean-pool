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

private theorem class_17_125439.subclass_20_125439 :
    boundedSieve 434 1000 4 20 125439 = true := by decide +kernel

private theorem class_17_125439.subclass_20_649727 :
    boundedSieve 434 1000 4 20 649727 = true := by decide +kernel

private theorem class_17_125439.subclass_20_387583 :
    boundedSieve 434 1000 4 20 387583 = true := by decide +kernel

private theorem class_17_125439.subclass_20_911871 :
    boundedSieve 434 1000 4 20 911871 = true := by decide +kernel

private theorem class_17_125439.subclass_20_256511 :
    boundedSieve 434 1000 4 20 256511 = true := by decide +kernel

private theorem class_17_125439.subclass_20_780799 :
    boundedSieve 434 1000 4 20 780799 = true := by decide +kernel

private theorem class_17_125439.subclass_20_518655 :
    boundedSieve 434 1000 4 20 518655 = true := by decide +kernel

private theorem class_17_125439.subclass_20_1042943 :
    boundedSieve 434 1000 4 20 1042943 = true := by decide +kernel

theorem class_17_125439 :
    boundedSieve 434 1000 7 17 125439 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 125439) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 125439) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 125439) ?_ ?_
        · exact class_17_125439.subclass_20_125439
        · exact class_17_125439.subclass_20_649727
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 387583) ?_ ?_
        · exact class_17_125439.subclass_20_387583
        · exact class_17_125439.subclass_20_911871
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 256511) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 256511) ?_ ?_
        · exact class_17_125439.subclass_20_256511
        · exact class_17_125439.subclass_20_780799
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 518655) ?_ ?_
        · exact class_17_125439.subclass_20_518655
        · exact class_17_125439.subclass_20_1042943

end Collatz.Certificate
