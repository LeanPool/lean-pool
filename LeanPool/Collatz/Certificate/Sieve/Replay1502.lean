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

private theorem class_17_126591.subclass_20_126591 :
    boundedSieve 434 1000 4 20 126591 = true := by decide +kernel

private theorem class_17_126591.subclass_20_650879 :
    boundedSieve 434 1000 4 20 650879 = true := by decide +kernel

private theorem class_17_126591.subclass_20_388735 :
    boundedSieve 434 1000 4 20 388735 = true := by decide +kernel

private theorem class_17_126591.subclass_20_913023 :
    boundedSieve 434 1000 4 20 913023 = true := by decide +kernel

private theorem class_17_126591.subclass_20_257663 :
    boundedSieve 434 1000 4 20 257663 = true := by decide +kernel

private theorem class_17_126591.subclass_20_781951 :
    boundedSieve 434 1000 4 20 781951 = true := by decide +kernel

private theorem class_17_126591.subclass_20_519807 :
    boundedSieve 434 1000 4 20 519807 = true := by decide +kernel

private theorem class_17_126591.subclass_20_1044095 :
    boundedSieve 434 1000 4 20 1044095 = true := by decide +kernel

theorem class_17_126591 :
    boundedSieve 434 1000 7 17 126591 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 126591) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 126591) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 126591) ?_ ?_
        · exact class_17_126591.subclass_20_126591
        · exact class_17_126591.subclass_20_650879
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 388735) ?_ ?_
        · exact class_17_126591.subclass_20_388735
        · exact class_17_126591.subclass_20_913023
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 257663) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 257663) ?_ ?_
        · exact class_17_126591.subclass_20_257663
        · exact class_17_126591.subclass_20_781951
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 519807) ?_ ?_
        · exact class_17_126591.subclass_20_519807
        · exact class_17_126591.subclass_20_1044095

end Collatz.Certificate
