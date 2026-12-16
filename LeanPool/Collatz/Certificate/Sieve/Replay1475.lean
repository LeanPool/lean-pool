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

private theorem class_17_108159.subclass_20_108159 :
    boundedSieve 434 1000 4 20 108159 = true := by decide +kernel

private theorem class_17_108159.subclass_20_632447 :
    boundedSieve 434 1000 4 20 632447 = true := by decide +kernel

private theorem class_17_108159.subclass_20_370303 :
    boundedSieve 434 1000 4 20 370303 = true := by decide +kernel

private theorem class_17_108159.subclass_20_894591 :
    boundedSieve 434 1000 4 20 894591 = true := by decide +kernel

private theorem class_17_108159.subclass_20_239231 :
    boundedSieve 434 1000 4 20 239231 = true := by decide +kernel

private theorem class_17_108159.subclass_20_763519 :
    boundedSieve 434 1000 4 20 763519 = true := by decide +kernel

private theorem class_17_108159.subclass_20_501375 :
    boundedSieve 434 1000 4 20 501375 = true := by decide +kernel

private theorem class_17_108159.subclass_20_1025663 :
    boundedSieve 434 1000 4 20 1025663 = true := by decide +kernel

theorem class_17_108159 :
    boundedSieve 434 1000 7 17 108159 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 108159) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 108159) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 108159) ?_ ?_
        · exact class_17_108159.subclass_20_108159
        · exact class_17_108159.subclass_20_632447
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 370303) ?_ ?_
        · exact class_17_108159.subclass_20_370303
        · exact class_17_108159.subclass_20_894591
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 239231) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 239231) ?_ ?_
        · exact class_17_108159.subclass_20_239231
        · exact class_17_108159.subclass_20_763519
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 501375) ?_ ?_
        · exact class_17_108159.subclass_20_501375
        · exact class_17_108159.subclass_20_1025663

end Collatz.Certificate
