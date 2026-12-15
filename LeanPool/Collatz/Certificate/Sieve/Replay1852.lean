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

private theorem class_17_29439.subclass_20_29439 :
    boundedSieve 434 1000 4 20 29439 = true := by decide +kernel

private theorem class_17_29439.subclass_20_553727 :
    boundedSieve 434 1000 4 20 553727 = true := by decide +kernel

private theorem class_17_29439.subclass_20_291583 :
    boundedSieve 434 1000 4 20 291583 = true := by decide +kernel

private theorem class_17_29439.subclass_20_815871 :
    boundedSieve 434 1000 4 20 815871 = true := by decide +kernel

private theorem class_17_29439.subclass_20_160511 :
    boundedSieve 434 1000 4 20 160511 = true := by decide +kernel

private theorem class_17_29439.subclass_20_684799 :
    boundedSieve 434 1000 4 20 684799 = true := by decide +kernel

private theorem class_17_29439.subclass_20_422655 :
    boundedSieve 434 1000 4 20 422655 = true := by decide +kernel

private theorem class_17_29439.subclass_20_946943 :
    boundedSieve 434 1000 4 20 946943 = true := by decide +kernel

theorem class_17_29439 :
    boundedSieve 434 1000 7 17 29439 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 29439) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 29439) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 29439) ?_ ?_
        · exact class_17_29439.subclass_20_29439
        · exact class_17_29439.subclass_20_553727
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 291583) ?_ ?_
        · exact class_17_29439.subclass_20_291583
        · exact class_17_29439.subclass_20_815871
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 160511) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 160511) ?_ ?_
        · exact class_17_29439.subclass_20_160511
        · exact class_17_29439.subclass_20_684799
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 422655) ?_ ?_
        · exact class_17_29439.subclass_20_422655
        · exact class_17_29439.subclass_20_946943

end Collatz.Certificate
