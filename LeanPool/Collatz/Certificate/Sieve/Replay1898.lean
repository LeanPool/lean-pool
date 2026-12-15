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

private theorem class_17_28415.subclass_20_28415 :
    boundedSieve 434 1000 4 20 28415 = true := by decide +kernel

private theorem class_17_28415.subclass_20_552703 :
    boundedSieve 434 1000 4 20 552703 = true := by decide +kernel

private theorem class_17_28415.subclass_20_290559 :
    boundedSieve 434 1000 4 20 290559 = true := by decide +kernel

private theorem class_17_28415.subclass_20_814847 :
    boundedSieve 434 1000 4 20 814847 = true := by decide +kernel

private theorem class_17_28415.subclass_20_159487 :
    boundedSieve 434 1000 4 20 159487 = true := by decide +kernel

private theorem class_17_28415.subclass_20_683775 :
    boundedSieve 434 1000 4 20 683775 = true := by decide +kernel

private theorem class_17_28415.subclass_20_421631 :
    boundedSieve 434 1000 4 20 421631 = true := by decide +kernel

private theorem class_17_28415.subclass_20_945919 :
    boundedSieve 434 1000 4 20 945919 = true := by decide +kernel

theorem class_17_28415 :
    boundedSieve 434 1000 7 17 28415 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 28415) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 28415) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 28415) ?_ ?_
        · exact class_17_28415.subclass_20_28415
        · exact class_17_28415.subclass_20_552703
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 290559) ?_ ?_
        · exact class_17_28415.subclass_20_290559
        · exact class_17_28415.subclass_20_814847
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 159487) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 159487) ?_ ?_
        · exact class_17_28415.subclass_20_159487
        · exact class_17_28415.subclass_20_683775
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 421631) ?_ ?_
        · exact class_17_28415.subclass_20_421631
        · exact class_17_28415.subclass_20_945919

end Collatz.Certificate
