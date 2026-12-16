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

private theorem class_17_69479.subclass_20_69479 :
    boundedSieve 434 1000 4 20 69479 = true := by decide +kernel

private theorem class_17_69479.subclass_20_593767 :
    boundedSieve 434 1000 4 20 593767 = true := by decide +kernel

private theorem class_17_69479.subclass_20_331623 :
    boundedSieve 434 1000 4 20 331623 = true := by decide +kernel

private theorem class_17_69479.subclass_20_855911 :
    boundedSieve 434 1000 4 20 855911 = true := by decide +kernel

private theorem class_17_69479.subclass_20_200551 :
    boundedSieve 434 1000 4 20 200551 = true := by decide +kernel

private theorem class_17_69479.subclass_20_724839 :
    boundedSieve 434 1000 4 20 724839 = true := by decide +kernel

private theorem class_17_69479.subclass_20_462695 :
    boundedSieve 434 1000 4 20 462695 = true := by decide +kernel

private theorem class_17_69479.subclass_20_986983 :
    boundedSieve 434 1000 4 20 986983 = true := by decide +kernel

theorem class_17_69479 :
    boundedSieve 434 1000 7 17 69479 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 69479) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 69479) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 69479) ?_ ?_
        · exact class_17_69479.subclass_20_69479
        · exact class_17_69479.subclass_20_593767
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 331623) ?_ ?_
        · exact class_17_69479.subclass_20_331623
        · exact class_17_69479.subclass_20_855911
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 200551) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 200551) ?_ ?_
        · exact class_17_69479.subclass_20_200551
        · exact class_17_69479.subclass_20_724839
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 462695) ?_ ?_
        · exact class_17_69479.subclass_20_462695
        · exact class_17_69479.subclass_20_986983

end Collatz.Certificate
