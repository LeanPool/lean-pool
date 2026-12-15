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

private theorem class_17_124351.subclass_20_124351 :
    boundedSieve 434 1000 4 20 124351 = true := by decide +kernel

private theorem class_17_124351.subclass_20_648639 :
    boundedSieve 434 1000 4 20 648639 = true := by decide +kernel

private theorem class_17_124351.subclass_20_386495 :
    boundedSieve 434 1000 4 20 386495 = true := by decide +kernel

private theorem class_17_124351.subclass_20_910783 :
    boundedSieve 434 1000 4 20 910783 = true := by decide +kernel

private theorem class_17_124351.subclass_20_255423 :
    boundedSieve 434 1000 4 20 255423 = true := by decide +kernel

private theorem class_17_124351.subclass_20_779711 :
    boundedSieve 434 1000 4 20 779711 = true := by decide +kernel

private theorem class_17_124351.subclass_20_517567 :
    boundedSieve 434 1000 4 20 517567 = true := by decide +kernel

private theorem class_17_124351.subclass_20_1041855 :
    boundedSieve 434 1000 4 20 1041855 = true := by decide +kernel

theorem class_17_124351 :
    boundedSieve 434 1000 7 17 124351 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 124351) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 124351) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 124351) ?_ ?_
        · exact class_17_124351.subclass_20_124351
        · exact class_17_124351.subclass_20_648639
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 386495) ?_ ?_
        · exact class_17_124351.subclass_20_386495
        · exact class_17_124351.subclass_20_910783
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 255423) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 255423) ?_ ?_
        · exact class_17_124351.subclass_20_255423
        · exact class_17_124351.subclass_20_779711
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 517567) ?_ ?_
        · exact class_17_124351.subclass_20_517567
        · exact class_17_124351.subclass_20_1041855

end Collatz.Certificate
