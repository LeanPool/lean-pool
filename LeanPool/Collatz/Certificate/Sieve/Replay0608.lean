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

private theorem class_17_29935.subclass_20_29935 :
    boundedSieve 434 1000 4 20 29935 = true := by decide +kernel

private theorem class_17_29935.subclass_20_554223 :
    boundedSieve 434 1000 4 20 554223 = true := by decide +kernel

private theorem class_17_29935.subclass_20_292079 :
    boundedSieve 434 1000 4 20 292079 = true := by decide +kernel

private theorem class_17_29935.subclass_20_816367 :
    boundedSieve 434 1000 4 20 816367 = true := by decide +kernel

private theorem class_17_29935.subclass_20_161007 :
    boundedSieve 434 1000 4 20 161007 = true := by decide +kernel

private theorem class_17_29935.subclass_20_685295 :
    boundedSieve 434 1000 4 20 685295 = true := by decide +kernel

private theorem class_17_29935.subclass_20_423151 :
    boundedSieve 434 1000 4 20 423151 = true := by decide +kernel

private theorem class_17_29935.subclass_20_947439 :
    boundedSieve 434 1000 4 20 947439 = true := by decide +kernel

theorem class_17_29935 :
    boundedSieve 434 1000 7 17 29935 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 29935) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 29935) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 29935) ?_ ?_
        · exact class_17_29935.subclass_20_29935
        · exact class_17_29935.subclass_20_554223
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 292079) ?_ ?_
        · exact class_17_29935.subclass_20_292079
        · exact class_17_29935.subclass_20_816367
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 161007) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 161007) ?_ ?_
        · exact class_17_29935.subclass_20_161007
        · exact class_17_29935.subclass_20_685295
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 423151) ?_ ?_
        · exact class_17_29935.subclass_20_423151
        · exact class_17_29935.subclass_20_947439

end Collatz.Certificate
