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

private theorem class_17_97279.subclass_20_97279 :
    boundedSieve 434 1000 4 20 97279 = true := by decide +kernel

private theorem class_17_97279.subclass_20_621567 :
    boundedSieve 434 1000 4 20 621567 = true := by decide +kernel

private theorem class_17_97279.subclass_20_359423 :
    boundedSieve 434 1000 4 20 359423 = true := by decide +kernel

private theorem class_17_97279.subclass_20_883711 :
    boundedSieve 434 1000 4 20 883711 = true := by decide +kernel

private theorem class_17_97279.subclass_20_228351 :
    boundedSieve 434 1000 4 20 228351 = true := by decide +kernel

private theorem class_17_97279.subclass_20_752639 :
    boundedSieve 434 1000 4 20 752639 = true := by decide +kernel

private theorem class_17_97279.subclass_20_490495 :
    boundedSieve 434 1000 4 20 490495 = true := by decide +kernel

private theorem class_17_97279.subclass_20_1014783 :
    boundedSieve 434 1000 4 20 1014783 = true := by decide +kernel

theorem class_17_97279 :
    boundedSieve 434 1000 7 17 97279 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 97279) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 97279) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 97279) ?_ ?_
        · exact class_17_97279.subclass_20_97279
        · exact class_17_97279.subclass_20_621567
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 359423) ?_ ?_
        · exact class_17_97279.subclass_20_359423
        · exact class_17_97279.subclass_20_883711
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 228351) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 228351) ?_ ?_
        · exact class_17_97279.subclass_20_228351
        · exact class_17_97279.subclass_20_752639
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 490495) ?_ ?_
        · exact class_17_97279.subclass_20_490495
        · exact class_17_97279.subclass_20_1014783

end Collatz.Certificate
