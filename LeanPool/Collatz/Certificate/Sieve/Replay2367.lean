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

private theorem class_17_54271.subclass_20_54271 :
    boundedSieve 434 1000 4 20 54271 = true := by decide +kernel

private theorem class_17_54271.subclass_20_578559 :
    boundedSieve 434 1000 4 20 578559 = true := by decide +kernel

private theorem class_17_54271.subclass_20_316415 :
    boundedSieve 434 1000 4 20 316415 = true := by decide +kernel

private theorem class_17_54271.subclass_20_840703 :
    boundedSieve 434 1000 4 20 840703 = true := by decide +kernel

private theorem class_17_54271.subclass_20_185343 :
    boundedSieve 434 1000 4 20 185343 = true := by decide +kernel

private theorem class_17_54271.subclass_20_709631 :
    boundedSieve 434 1000 4 20 709631 = true := by decide +kernel

private theorem class_17_54271.subclass_20_447487 :
    boundedSieve 434 1000 4 20 447487 = true := by decide +kernel

private theorem class_17_54271.subclass_20_971775 :
    boundedSieve 434 1000 4 20 971775 = true := by decide +kernel

theorem class_17_54271 :
    boundedSieve 434 1000 7 17 54271 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 54271) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 54271) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 54271) ?_ ?_
        · exact class_17_54271.subclass_20_54271
        · exact class_17_54271.subclass_20_578559
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 316415) ?_ ?_
        · exact class_17_54271.subclass_20_316415
        · exact class_17_54271.subclass_20_840703
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 185343) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 185343) ?_ ?_
        · exact class_17_54271.subclass_20_185343
        · exact class_17_54271.subclass_20_709631
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 447487) ?_ ?_
        · exact class_17_54271.subclass_20_447487
        · exact class_17_54271.subclass_20_971775

end Collatz.Certificate
