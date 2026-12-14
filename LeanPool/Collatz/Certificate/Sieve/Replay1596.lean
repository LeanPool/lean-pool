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

private theorem class_17_13983.subclass_20_13983 :
    boundedSieve 434 1000 4 20 13983 = true := by decide +kernel

private theorem class_17_13983.subclass_20_538271 :
    boundedSieve 434 1000 4 20 538271 = true := by decide +kernel

private theorem class_17_13983.subclass_20_276127 :
    boundedSieve 434 1000 4 20 276127 = true := by decide +kernel

private theorem class_17_13983.subclass_20_800415 :
    boundedSieve 434 1000 4 20 800415 = true := by decide +kernel

private theorem class_17_13983.subclass_20_145055 :
    boundedSieve 434 1000 4 20 145055 = true := by decide +kernel

private theorem class_17_13983.subclass_20_669343 :
    boundedSieve 434 1000 4 20 669343 = true := by decide +kernel

private theorem class_17_13983.subclass_20_407199 :
    boundedSieve 434 1000 4 20 407199 = true := by decide +kernel

private theorem class_17_13983.subclass_20_931487 :
    boundedSieve 434 1000 4 20 931487 = true := by decide +kernel

theorem class_17_13983 :
    boundedSieve 434 1000 7 17 13983 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 13983) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 13983) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 13983) ?_ ?_
        · exact class_17_13983.subclass_20_13983
        · exact class_17_13983.subclass_20_538271
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 276127) ?_ ?_
        · exact class_17_13983.subclass_20_276127
        · exact class_17_13983.subclass_20_800415
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 145055) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 145055) ?_ ?_
        · exact class_17_13983.subclass_20_145055
        · exact class_17_13983.subclass_20_669343
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 407199) ?_ ?_
        · exact class_17_13983.subclass_20_407199
        · exact class_17_13983.subclass_20_931487

end Collatz.Certificate
