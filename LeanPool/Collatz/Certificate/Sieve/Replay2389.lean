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

private theorem class_17_39935.subclass_20_39935 :
    boundedSieve 434 1000 4 20 39935 = true := by decide +kernel

private theorem class_17_39935.subclass_20_564223 :
    boundedSieve 434 1000 4 20 564223 = true := by decide +kernel

private theorem class_17_39935.subclass_20_302079 :
    boundedSieve 434 1000 4 20 302079 = true := by decide +kernel

private theorem class_17_39935.subclass_20_826367 :
    boundedSieve 434 1000 4 20 826367 = true := by decide +kernel

private theorem class_17_39935.subclass_20_171007 :
    boundedSieve 434 1000 4 20 171007 = true := by decide +kernel

private theorem class_17_39935.subclass_20_695295 :
    boundedSieve 434 1000 4 20 695295 = true := by decide +kernel

private theorem class_17_39935.subclass_20_433151 :
    boundedSieve 434 1000 4 20 433151 = true := by decide +kernel

private theorem class_17_39935.subclass_20_957439 :
    boundedSieve 434 1000 4 20 957439 = true := by decide +kernel

theorem class_17_39935 :
    boundedSieve 434 1000 7 17 39935 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 39935) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 39935) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 39935) ?_ ?_
        · exact class_17_39935.subclass_20_39935
        · exact class_17_39935.subclass_20_564223
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 302079) ?_ ?_
        · exact class_17_39935.subclass_20_302079
        · exact class_17_39935.subclass_20_826367
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 171007) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 171007) ?_ ?_
        · exact class_17_39935.subclass_20_171007
        · exact class_17_39935.subclass_20_695295
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 433151) ?_ ?_
        · exact class_17_39935.subclass_20_433151
        · exact class_17_39935.subclass_20_957439

end Collatz.Certificate
