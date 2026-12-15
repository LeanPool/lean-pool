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

private theorem class_17_83739.subclass_20_83739 :
    boundedSieve 434 1000 4 20 83739 = true := by decide +kernel

private theorem class_17_83739.subclass_20_608027 :
    boundedSieve 434 1000 4 20 608027 = true := by decide +kernel

private theorem class_17_83739.subclass_20_345883 :
    boundedSieve 434 1000 4 20 345883 = true := by decide +kernel

private theorem class_17_83739.subclass_20_870171 :
    boundedSieve 434 1000 4 20 870171 = true := by decide +kernel

private theorem class_17_83739.subclass_20_214811 :
    boundedSieve 434 1000 4 20 214811 = true := by decide +kernel

private theorem class_17_83739.subclass_20_739099 :
    boundedSieve 434 1000 4 20 739099 = true := by decide +kernel

private theorem class_17_83739.subclass_20_476955 :
    boundedSieve 434 1000 4 20 476955 = true := by decide +kernel

private theorem class_17_83739.subclass_20_1001243 :
    boundedSieve 434 1000 4 20 1001243 = true := by decide +kernel

theorem class_17_83739 :
    boundedSieve 434 1000 7 17 83739 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 83739) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 83739) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 83739) ?_ ?_
        · exact class_17_83739.subclass_20_83739
        · exact class_17_83739.subclass_20_608027
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 345883) ?_ ?_
        · exact class_17_83739.subclass_20_345883
        · exact class_17_83739.subclass_20_870171
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 214811) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 214811) ?_ ?_
        · exact class_17_83739.subclass_20_214811
        · exact class_17_83739.subclass_20_739099
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 476955) ?_ ?_
        · exact class_17_83739.subclass_20_476955
        · exact class_17_83739.subclass_20_1001243

end Collatz.Certificate
