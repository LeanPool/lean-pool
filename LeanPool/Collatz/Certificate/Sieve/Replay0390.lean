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

private theorem class_17_14495.subclass_20_14495 :
    boundedSieve 434 1000 4 20 14495 = true := by decide +kernel

private theorem class_17_14495.subclass_20_538783 :
    boundedSieve 434 1000 4 20 538783 = true := by decide +kernel

private theorem class_17_14495.subclass_20_276639 :
    boundedSieve 434 1000 4 20 276639 = true := by decide +kernel

private theorem class_17_14495.subclass_20_800927 :
    boundedSieve 434 1000 4 20 800927 = true := by decide +kernel

private theorem class_17_14495.subclass_20_145567 :
    boundedSieve 434 1000 4 20 145567 = true := by decide +kernel

private theorem class_17_14495.subclass_20_669855 :
    boundedSieve 434 1000 4 20 669855 = true := by decide +kernel

private theorem class_17_14495.subclass_20_407711 :
    boundedSieve 434 1000 4 20 407711 = true := by decide +kernel

private theorem class_17_14495.subclass_20_931999 :
    boundedSieve 434 1000 4 20 931999 = true := by decide +kernel

theorem class_17_14495 :
    boundedSieve 434 1000 7 17 14495 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 14495) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 14495) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 14495) ?_ ?_
        · exact class_17_14495.subclass_20_14495
        · exact class_17_14495.subclass_20_538783
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 276639) ?_ ?_
        · exact class_17_14495.subclass_20_276639
        · exact class_17_14495.subclass_20_800927
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 145567) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 145567) ?_ ?_
        · exact class_17_14495.subclass_20_145567
        · exact class_17_14495.subclass_20_669855
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 407711) ?_ ?_
        · exact class_17_14495.subclass_20_407711
        · exact class_17_14495.subclass_20_931999

end Collatz.Certificate
