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

private theorem class_17_123839.subclass_20_123839 :
    boundedSieve 434 1000 4 20 123839 = true := by decide +kernel

private theorem class_17_123839.subclass_20_648127 :
    boundedSieve 434 1000 4 20 648127 = true := by decide +kernel

private theorem class_17_123839.subclass_20_385983 :
    boundedSieve 434 1000 4 20 385983 = true := by decide +kernel

private theorem class_17_123839.subclass_20_910271 :
    boundedSieve 434 1000 4 20 910271 = true := by decide +kernel

private theorem class_17_123839.subclass_20_254911 :
    boundedSieve 434 1000 4 20 254911 = true := by decide +kernel

private theorem class_17_123839.subclass_20_779199 :
    boundedSieve 434 1000 4 20 779199 = true := by decide +kernel

private theorem class_17_123839.subclass_20_517055 :
    boundedSieve 434 1000 4 20 517055 = true := by decide +kernel

private theorem class_17_123839.subclass_20_1041343 :
    boundedSieve 434 1000 4 20 1041343 = true := by decide +kernel

theorem class_17_123839 :
    boundedSieve 434 1000 7 17 123839 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 123839) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 123839) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 123839) ?_ ?_
        · exact class_17_123839.subclass_20_123839
        · exact class_17_123839.subclass_20_648127
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 385983) ?_ ?_
        · exact class_17_123839.subclass_20_385983
        · exact class_17_123839.subclass_20_910271
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 254911) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 254911) ?_ ?_
        · exact class_17_123839.subclass_20_254911
        · exact class_17_123839.subclass_20_779199
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 517055) ?_ ?_
        · exact class_17_123839.subclass_20_517055
        · exact class_17_123839.subclass_20_1041343

end Collatz.Certificate
