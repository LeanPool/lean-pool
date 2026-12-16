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

private theorem class_17_44271.subclass_20_44271 :
    boundedSieve 434 1000 4 20 44271 = true := by decide +kernel

private theorem class_17_44271.subclass_20_568559 :
    boundedSieve 434 1000 4 20 568559 = true := by decide +kernel

private theorem class_17_44271.subclass_20_306415 :
    boundedSieve 434 1000 4 20 306415 = true := by decide +kernel

private theorem class_17_44271.subclass_20_830703 :
    boundedSieve 434 1000 4 20 830703 = true := by decide +kernel

private theorem class_17_44271.subclass_20_175343 :
    boundedSieve 434 1000 4 20 175343 = true := by decide +kernel

private theorem class_17_44271.subclass_20_699631 :
    boundedSieve 434 1000 4 20 699631 = true := by decide +kernel

private theorem class_17_44271.subclass_20_437487 :
    boundedSieve 434 1000 4 20 437487 = true := by decide +kernel

private theorem class_17_44271.subclass_20_961775 :
    boundedSieve 434 1000 4 20 961775 = true := by decide +kernel

theorem class_17_44271 :
    boundedSieve 434 1000 7 17 44271 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 44271) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 44271) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 44271) ?_ ?_
        · exact class_17_44271.subclass_20_44271
        · exact class_17_44271.subclass_20_568559
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 306415) ?_ ?_
        · exact class_17_44271.subclass_20_306415
        · exact class_17_44271.subclass_20_830703
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 175343) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 175343) ?_ ?_
        · exact class_17_44271.subclass_20_175343
        · exact class_17_44271.subclass_20_699631
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 437487) ?_ ?_
        · exact class_17_44271.subclass_20_437487
        · exact class_17_44271.subclass_20_961775

end Collatz.Certificate
