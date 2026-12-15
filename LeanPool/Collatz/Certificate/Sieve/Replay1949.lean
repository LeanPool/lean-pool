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

private theorem class_17_67355.subclass_20_67355 :
    boundedSieve 434 1000 4 20 67355 = true := by decide +kernel

private theorem class_17_67355.subclass_20_591643 :
    boundedSieve 434 1000 4 20 591643 = true := by decide +kernel

private theorem class_17_67355.subclass_20_329499 :
    boundedSieve 434 1000 4 20 329499 = true := by decide +kernel

private theorem class_17_67355.subclass_20_853787 :
    boundedSieve 434 1000 4 20 853787 = true := by decide +kernel

private theorem class_17_67355.subclass_20_198427 :
    boundedSieve 434 1000 4 20 198427 = true := by decide +kernel

private theorem class_17_67355.subclass_20_722715 :
    boundedSieve 434 1000 4 20 722715 = true := by decide +kernel

private theorem class_17_67355.subclass_20_460571 :
    boundedSieve 434 1000 4 20 460571 = true := by decide +kernel

private theorem class_17_67355.subclass_20_984859 :
    boundedSieve 434 1000 4 20 984859 = true := by decide +kernel

theorem class_17_67355 :
    boundedSieve 434 1000 7 17 67355 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 67355) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 67355) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 67355) ?_ ?_
        · exact class_17_67355.subclass_20_67355
        · exact class_17_67355.subclass_20_591643
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 329499) ?_ ?_
        · exact class_17_67355.subclass_20_329499
        · exact class_17_67355.subclass_20_853787
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 198427) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 198427) ?_ ?_
        · exact class_17_67355.subclass_20_198427
        · exact class_17_67355.subclass_20_722715
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 460571) ?_ ?_
        · exact class_17_67355.subclass_20_460571
        · exact class_17_67355.subclass_20_984859

end Collatz.Certificate
