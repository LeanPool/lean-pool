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

private theorem class_17_95679.subclass_20_95679 :
    boundedSieve 434 1000 4 20 95679 = true := by decide +kernel

private theorem class_17_95679.subclass_20_619967 :
    boundedSieve 434 1000 4 20 619967 = true := by decide +kernel

private theorem class_17_95679.subclass_20_357823 :
    boundedSieve 434 1000 4 20 357823 = true := by decide +kernel

private theorem class_17_95679.subclass_20_882111 :
    boundedSieve 434 1000 4 20 882111 = true := by decide +kernel

private theorem class_17_95679.subclass_20_226751 :
    boundedSieve 434 1000 4 20 226751 = true := by decide +kernel

private theorem class_17_95679.subclass_20_751039 :
    boundedSieve 434 1000 4 20 751039 = true := by decide +kernel

private theorem class_17_95679.subclass_20_488895 :
    boundedSieve 434 1000 4 20 488895 = true := by decide +kernel

private theorem class_17_95679.subclass_20_1013183 :
    boundedSieve 434 1000 4 20 1013183 = true := by decide +kernel

theorem class_17_95679 :
    boundedSieve 434 1000 7 17 95679 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 95679) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 95679) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 95679) ?_ ?_
        · exact class_17_95679.subclass_20_95679
        · exact class_17_95679.subclass_20_619967
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 357823) ?_ ?_
        · exact class_17_95679.subclass_20_357823
        · exact class_17_95679.subclass_20_882111
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 226751) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 226751) ?_ ?_
        · exact class_17_95679.subclass_20_226751
        · exact class_17_95679.subclass_20_751039
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 488895) ?_ ?_
        · exact class_17_95679.subclass_20_488895
        · exact class_17_95679.subclass_20_1013183

end Collatz.Certificate
