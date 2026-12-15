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

private theorem class_17_122879.subclass_20_122879 :
    boundedSieve 434 1000 4 20 122879 = true := by decide +kernel

private theorem class_17_122879.subclass_20_647167 :
    boundedSieve 434 1000 4 20 647167 = true := by decide +kernel

private theorem class_17_122879.subclass_20_385023 :
    boundedSieve 434 1000 4 20 385023 = true := by decide +kernel

private theorem class_17_122879.subclass_20_909311 :
    boundedSieve 434 1000 4 20 909311 = true := by decide +kernel

private theorem class_17_122879.subclass_20_253951 :
    boundedSieve 434 1000 4 20 253951 = true := by decide +kernel

private theorem class_17_122879.subclass_20_778239 :
    boundedSieve 434 1000 4 20 778239 = true := by decide +kernel

private theorem class_17_122879.subclass_20_516095 :
    boundedSieve 434 1000 4 20 516095 = true := by decide +kernel

private theorem class_17_122879.subclass_20_1040383 :
    boundedSieve 434 1000 4 20 1040383 = true := by decide +kernel

theorem class_17_122879 :
    boundedSieve 434 1000 7 17 122879 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 122879) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 122879) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 122879) ?_ ?_
        · exact class_17_122879.subclass_20_122879
        · exact class_17_122879.subclass_20_647167
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 385023) ?_ ?_
        · exact class_17_122879.subclass_20_385023
        · exact class_17_122879.subclass_20_909311
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 253951) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 253951) ?_ ?_
        · exact class_17_122879.subclass_20_253951
        · exact class_17_122879.subclass_20_778239
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 516095) ?_ ?_
        · exact class_17_122879.subclass_20_516095
        · exact class_17_122879.subclass_20_1040383

end Collatz.Certificate
