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

private theorem class_17_122303.subclass_20_122303 :
    boundedSieve 434 1000 4 20 122303 = true := by decide +kernel

private theorem class_17_122303.subclass_20_646591 :
    boundedSieve 434 1000 4 20 646591 = true := by decide +kernel

private theorem class_17_122303.subclass_20_384447 :
    boundedSieve 434 1000 4 20 384447 = true := by decide +kernel

private theorem class_17_122303.subclass_20_908735 :
    boundedSieve 434 1000 4 20 908735 = true := by decide +kernel

private theorem class_17_122303.subclass_20_253375 :
    boundedSieve 434 1000 4 20 253375 = true := by decide +kernel

private theorem class_17_122303.subclass_20_777663 :
    boundedSieve 434 1000 4 20 777663 = true := by decide +kernel

private theorem class_17_122303.subclass_20_515519 :
    boundedSieve 434 1000 4 20 515519 = true := by decide +kernel

private theorem class_17_122303.subclass_20_1039807 :
    boundedSieve 434 1000 4 20 1039807 = true := by decide +kernel

theorem class_17_122303 :
    boundedSieve 434 1000 7 17 122303 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 122303) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 122303) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 122303) ?_ ?_
        · exact class_17_122303.subclass_20_122303
        · exact class_17_122303.subclass_20_646591
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 384447) ?_ ?_
        · exact class_17_122303.subclass_20_384447
        · exact class_17_122303.subclass_20_908735
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 253375) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 253375) ?_ ?_
        · exact class_17_122303.subclass_20_253375
        · exact class_17_122303.subclass_20_777663
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 515519) ?_ ?_
        · exact class_17_122303.subclass_20_515519
        · exact class_17_122303.subclass_20_1039807

end Collatz.Certificate
