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

private theorem class_17_129183.subclass_20_129183 :
    boundedSieve 434 1000 4 20 129183 = true := by decide +kernel

private theorem class_17_129183.subclass_20_653471 :
    boundedSieve 434 1000 4 20 653471 = true := by decide +kernel

private theorem class_17_129183.subclass_20_391327 :
    boundedSieve 434 1000 4 20 391327 = true := by decide +kernel

private theorem class_17_129183.subclass_20_915615 :
    boundedSieve 434 1000 4 20 915615 = true := by decide +kernel

private theorem class_17_129183.subclass_20_260255 :
    boundedSieve 434 1000 4 20 260255 = true := by decide +kernel

private theorem class_17_129183.subclass_20_784543 :
    boundedSieve 434 1000 4 20 784543 = true := by decide +kernel

private theorem class_17_129183.subclass_20_522399 :
    boundedSieve 434 1000 4 20 522399 = true := by decide +kernel

private theorem class_17_129183.subclass_20_1046687 :
    boundedSieve 434 1000 4 20 1046687 = true := by decide +kernel

theorem class_17_129183 :
    boundedSieve 434 1000 7 17 129183 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 129183) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 129183) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 129183) ?_ ?_
        · exact class_17_129183.subclass_20_129183
        · exact class_17_129183.subclass_20_653471
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 391327) ?_ ?_
        · exact class_17_129183.subclass_20_391327
        · exact class_17_129183.subclass_20_915615
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 260255) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 260255) ?_ ?_
        · exact class_17_129183.subclass_20_260255
        · exact class_17_129183.subclass_20_784543
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 522399) ?_ ?_
        · exact class_17_129183.subclass_20_522399
        · exact class_17_129183.subclass_20_1046687

end Collatz.Certificate
