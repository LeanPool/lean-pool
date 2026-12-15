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

private theorem class_17_45307.subclass_20_45307 :
    boundedSieve 434 1000 4 20 45307 = true := by decide +kernel

private theorem class_17_45307.subclass_20_569595 :
    boundedSieve 434 1000 4 20 569595 = true := by decide +kernel

private theorem class_17_45307.subclass_20_307451 :
    boundedSieve 434 1000 4 20 307451 = true := by decide +kernel

private theorem class_17_45307.subclass_20_831739 :
    boundedSieve 434 1000 4 20 831739 = true := by decide +kernel

private theorem class_17_45307.subclass_20_176379 :
    boundedSieve 434 1000 4 20 176379 = true := by decide +kernel

private theorem class_17_45307.subclass_20_700667 :
    boundedSieve 434 1000 4 20 700667 = true := by decide +kernel

private theorem class_17_45307.subclass_20_438523 :
    boundedSieve 434 1000 4 20 438523 = true := by decide +kernel

private theorem class_17_45307.subclass_20_962811 :
    boundedSieve 434 1000 4 20 962811 = true := by decide +kernel

theorem class_17_45307 :
    boundedSieve 434 1000 7 17 45307 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 45307) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 45307) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 45307) ?_ ?_
        · exact class_17_45307.subclass_20_45307
        · exact class_17_45307.subclass_20_569595
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 307451) ?_ ?_
        · exact class_17_45307.subclass_20_307451
        · exact class_17_45307.subclass_20_831739
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 176379) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 176379) ?_ ?_
        · exact class_17_45307.subclass_20_176379
        · exact class_17_45307.subclass_20_700667
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 438523) ?_ ?_
        · exact class_17_45307.subclass_20_438523
        · exact class_17_45307.subclass_20_962811

end Collatz.Certificate
