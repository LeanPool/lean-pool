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

private theorem class_17_65307.subclass_20_65307 :
    boundedSieve 434 1000 4 20 65307 = true := by decide +kernel

private theorem class_17_65307.subclass_20_589595 :
    boundedSieve 434 1000 4 20 589595 = true := by decide +kernel

private theorem class_17_65307.subclass_20_327451 :
    boundedSieve 434 1000 4 20 327451 = true := by decide +kernel

private theorem class_17_65307.subclass_20_851739 :
    boundedSieve 434 1000 4 20 851739 = true := by decide +kernel

private theorem class_17_65307.subclass_20_196379 :
    boundedSieve 434 1000 4 20 196379 = true := by decide +kernel

private theorem class_17_65307.subclass_20_720667 :
    boundedSieve 434 1000 4 20 720667 = true := by decide +kernel

private theorem class_17_65307.subclass_20_458523 :
    boundedSieve 434 1000 4 20 458523 = true := by decide +kernel

private theorem class_17_65307.subclass_20_982811 :
    boundedSieve 434 1000 4 20 982811 = true := by decide +kernel

theorem class_17_65307 :
    boundedSieve 434 1000 7 17 65307 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 65307) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 65307) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 65307) ?_ ?_
        · exact class_17_65307.subclass_20_65307
        · exact class_17_65307.subclass_20_589595
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 327451) ?_ ?_
        · exact class_17_65307.subclass_20_327451
        · exact class_17_65307.subclass_20_851739
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 196379) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 196379) ?_ ?_
        · exact class_17_65307.subclass_20_196379
        · exact class_17_65307.subclass_20_720667
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 458523) ?_ ?_
        · exact class_17_65307.subclass_20_458523
        · exact class_17_65307.subclass_20_982811

end Collatz.Certificate
