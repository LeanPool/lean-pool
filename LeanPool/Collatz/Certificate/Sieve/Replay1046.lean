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

private theorem class_17_34239.subclass_20_34239 :
    boundedSieve 434 1000 4 20 34239 = true := by decide +kernel

private theorem class_17_34239.subclass_20_558527 :
    boundedSieve 434 1000 4 20 558527 = true := by decide +kernel

private theorem class_17_34239.subclass_20_296383 :
    boundedSieve 434 1000 4 20 296383 = true := by decide +kernel

private theorem class_17_34239.subclass_20_820671 :
    boundedSieve 434 1000 4 20 820671 = true := by decide +kernel

private theorem class_17_34239.subclass_20_165311 :
    boundedSieve 434 1000 4 20 165311 = true := by decide +kernel

private theorem class_17_34239.subclass_20_689599 :
    boundedSieve 434 1000 4 20 689599 = true := by decide +kernel

private theorem class_17_34239.subclass_20_427455 :
    boundedSieve 434 1000 4 20 427455 = true := by decide +kernel

private theorem class_17_34239.subclass_20_951743 :
    boundedSieve 434 1000 4 20 951743 = true := by decide +kernel

theorem class_17_34239 :
    boundedSieve 434 1000 7 17 34239 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 34239) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 34239) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 34239) ?_ ?_
        · exact class_17_34239.subclass_20_34239
        · exact class_17_34239.subclass_20_558527
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 296383) ?_ ?_
        · exact class_17_34239.subclass_20_296383
        · exact class_17_34239.subclass_20_820671
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 165311) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 165311) ?_ ?_
        · exact class_17_34239.subclass_20_165311
        · exact class_17_34239.subclass_20_689599
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 427455) ?_ ?_
        · exact class_17_34239.subclass_20_427455
        · exact class_17_34239.subclass_20_951743

end Collatz.Certificate
