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

private theorem class_17_28671.subclass_20_28671 :
    boundedSieve 434 1000 4 20 28671 = true := by decide +kernel

private theorem class_17_28671.subclass_20_552959 :
    boundedSieve 434 1000 4 20 552959 = true := by decide +kernel

private theorem class_17_28671.subclass_20_290815 :
    boundedSieve 434 1000 4 20 290815 = true := by decide +kernel

private theorem class_17_28671.subclass_20_815103 :
    boundedSieve 434 1000 4 20 815103 = true := by decide +kernel

private theorem class_17_28671.subclass_20_159743 :
    boundedSieve 434 1000 4 20 159743 = true := by decide +kernel

private theorem class_17_28671.subclass_20_684031 :
    boundedSieve 434 1000 4 20 684031 = true := by decide +kernel

private theorem class_17_28671.subclass_20_421887 :
    boundedSieve 434 1000 4 20 421887 = true := by decide +kernel

private theorem class_17_28671.subclass_20_946175 :
    boundedSieve 434 1000 4 20 946175 = true := by decide +kernel

theorem class_17_28671 :
    boundedSieve 434 1000 7 17 28671 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 28671) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 28671) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 28671) ?_ ?_
        · exact class_17_28671.subclass_20_28671
        · exact class_17_28671.subclass_20_552959
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 290815) ?_ ?_
        · exact class_17_28671.subclass_20_290815
        · exact class_17_28671.subclass_20_815103
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 159743) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 159743) ?_ ?_
        · exact class_17_28671.subclass_20_159743
        · exact class_17_28671.subclass_20_684031
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 421887) ?_ ?_
        · exact class_17_28671.subclass_20_421887
        · exact class_17_28671.subclass_20_946175

end Collatz.Certificate
