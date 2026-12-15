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

private theorem class_17_124927.subclass_20_124927 :
    boundedSieve 434 1000 4 20 124927 = true := by decide +kernel

private theorem class_17_124927.subclass_20_649215 :
    boundedSieve 434 1000 4 20 649215 = true := by decide +kernel

private theorem class_17_124927.subclass_20_387071 :
    boundedSieve 434 1000 4 20 387071 = true := by decide +kernel

private theorem class_17_124927.subclass_20_911359 :
    boundedSieve 434 1000 4 20 911359 = true := by decide +kernel

private theorem class_17_124927.subclass_20_255999 :
    boundedSieve 434 1000 4 20 255999 = true := by decide +kernel

private theorem class_17_124927.subclass_20_780287 :
    boundedSieve 434 1000 4 20 780287 = true := by decide +kernel

private theorem class_17_124927.subclass_20_518143 :
    boundedSieve 434 1000 4 20 518143 = true := by decide +kernel

private theorem class_17_124927.subclass_20_1042431 :
    boundedSieve 434 1000 4 20 1042431 = true := by decide +kernel

theorem class_17_124927 :
    boundedSieve 434 1000 7 17 124927 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 124927) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 124927) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 124927) ?_ ?_
        · exact class_17_124927.subclass_20_124927
        · exact class_17_124927.subclass_20_649215
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 387071) ?_ ?_
        · exact class_17_124927.subclass_20_387071
        · exact class_17_124927.subclass_20_911359
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 255999) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 255999) ?_ ?_
        · exact class_17_124927.subclass_20_255999
        · exact class_17_124927.subclass_20_780287
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 518143) ?_ ?_
        · exact class_17_124927.subclass_20_518143
        · exact class_17_124927.subclass_20_1042431

end Collatz.Certificate
