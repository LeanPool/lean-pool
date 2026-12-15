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

private theorem class_17_70299.subclass_20_70299 :
    boundedSieve 434 1000 4 20 70299 = true := by decide +kernel

private theorem class_17_70299.subclass_20_594587 :
    boundedSieve 434 1000 4 20 594587 = true := by decide +kernel

private theorem class_17_70299.subclass_20_332443 :
    boundedSieve 434 1000 4 20 332443 = true := by decide +kernel

private theorem class_17_70299.subclass_20_856731 :
    boundedSieve 434 1000 4 20 856731 = true := by decide +kernel

private theorem class_17_70299.subclass_20_201371 :
    boundedSieve 434 1000 4 20 201371 = true := by decide +kernel

private theorem class_17_70299.subclass_20_725659 :
    boundedSieve 434 1000 4 20 725659 = true := by decide +kernel

private theorem class_17_70299.subclass_20_463515 :
    boundedSieve 434 1000 4 20 463515 = true := by decide +kernel

private theorem class_17_70299.subclass_20_987803 :
    boundedSieve 434 1000 4 20 987803 = true := by decide +kernel

theorem class_17_70299 :
    boundedSieve 434 1000 7 17 70299 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 70299) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 70299) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 70299) ?_ ?_
        · exact class_17_70299.subclass_20_70299
        · exact class_17_70299.subclass_20_594587
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 332443) ?_ ?_
        · exact class_17_70299.subclass_20_332443
        · exact class_17_70299.subclass_20_856731
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 201371) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 201371) ?_ ?_
        · exact class_17_70299.subclass_20_201371
        · exact class_17_70299.subclass_20_725659
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 463515) ?_ ?_
        · exact class_17_70299.subclass_20_463515
        · exact class_17_70299.subclass_20_987803

end Collatz.Certificate
