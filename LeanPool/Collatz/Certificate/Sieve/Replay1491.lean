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

private theorem class_17_20095.subclass_20_20095 :
    boundedSieve 434 1000 4 20 20095 = true := by decide +kernel

private theorem class_17_20095.subclass_20_544383 :
    boundedSieve 434 1000 4 20 544383 = true := by decide +kernel

private theorem class_17_20095.subclass_20_282239 :
    boundedSieve 434 1000 4 20 282239 = true := by decide +kernel

private theorem class_17_20095.subclass_20_806527 :
    boundedSieve 434 1000 4 20 806527 = true := by decide +kernel

private theorem class_17_20095.subclass_20_151167 :
    boundedSieve 434 1000 4 20 151167 = true := by decide +kernel

private theorem class_17_20095.subclass_20_675455 :
    boundedSieve 434 1000 4 20 675455 = true := by decide +kernel

private theorem class_17_20095.subclass_20_413311 :
    boundedSieve 434 1000 4 20 413311 = true := by decide +kernel

private theorem class_17_20095.subclass_20_937599 :
    boundedSieve 434 1000 4 20 937599 = true := by decide +kernel

theorem class_17_20095 :
    boundedSieve 434 1000 7 17 20095 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 20095) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 20095) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 20095) ?_ ?_
        · exact class_17_20095.subclass_20_20095
        · exact class_17_20095.subclass_20_544383
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 282239) ?_ ?_
        · exact class_17_20095.subclass_20_282239
        · exact class_17_20095.subclass_20_806527
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 151167) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 151167) ?_ ?_
        · exact class_17_20095.subclass_20_151167
        · exact class_17_20095.subclass_20_675455
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 413311) ?_ ?_
        · exact class_17_20095.subclass_20_413311
        · exact class_17_20095.subclass_20_937599

end Collatz.Certificate
