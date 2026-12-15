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

private theorem class_17_26471.subclass_20_26471 :
    boundedSieve 434 1000 4 20 26471 = true := by decide +kernel

private theorem class_17_26471.subclass_20_550759 :
    boundedSieve 434 1000 4 20 550759 = true := by decide +kernel

private theorem class_17_26471.subclass_20_288615 :
    boundedSieve 434 1000 4 20 288615 = true := by decide +kernel

private theorem class_17_26471.subclass_20_812903 :
    boundedSieve 434 1000 4 20 812903 = true := by decide +kernel

private theorem class_17_26471.subclass_20_157543 :
    boundedSieve 434 1000 4 20 157543 = true := by decide +kernel

private theorem class_17_26471.subclass_20_681831 :
    boundedSieve 434 1000 4 20 681831 = true := by decide +kernel

private theorem class_17_26471.subclass_20_419687 :
    boundedSieve 434 1000 4 20 419687 = true := by decide +kernel

private theorem class_17_26471.subclass_20_943975 :
    boundedSieve 434 1000 4 20 943975 = true := by decide +kernel

theorem class_17_26471 :
    boundedSieve 434 1000 7 17 26471 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 26471) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 26471) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 26471) ?_ ?_
        · exact class_17_26471.subclass_20_26471
        · exact class_17_26471.subclass_20_550759
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 288615) ?_ ?_
        · exact class_17_26471.subclass_20_288615
        · exact class_17_26471.subclass_20_812903
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 157543) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 157543) ?_ ?_
        · exact class_17_26471.subclass_20_157543
        · exact class_17_26471.subclass_20_681831
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 419687) ?_ ?_
        · exact class_17_26471.subclass_20_419687
        · exact class_17_26471.subclass_20_943975

end Collatz.Certificate
