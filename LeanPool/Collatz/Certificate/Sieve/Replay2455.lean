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

private theorem class_17_49151.subclass_20_49151 :
    boundedSieve 434 1000 4 20 49151 = true := by decide +kernel

private theorem class_17_49151.subclass_20_573439 :
    boundedSieve 434 1000 4 20 573439 = true := by decide +kernel

private theorem class_17_49151.subclass_20_311295 :
    boundedSieve 434 1000 4 20 311295 = true := by decide +kernel

private theorem class_17_49151.subclass_20_835583 :
    boundedSieve 434 1000 4 20 835583 = true := by decide +kernel

private theorem class_17_49151.subclass_20_180223 :
    boundedSieve 434 1000 4 20 180223 = true := by decide +kernel

private theorem class_17_49151.subclass_20_704511 :
    boundedSieve 434 1000 4 20 704511 = true := by decide +kernel

private theorem class_17_49151.subclass_20_442367 :
    boundedSieve 434 1000 4 20 442367 = true := by decide +kernel

private theorem class_17_49151.subclass_20_966655 :
    boundedSieve 434 1000 4 20 966655 = true := by decide +kernel

theorem class_17_49151 :
    boundedSieve 434 1000 7 17 49151 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 49151) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 49151) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 49151) ?_ ?_
        · exact class_17_49151.subclass_20_49151
        · exact class_17_49151.subclass_20_573439
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 311295) ?_ ?_
        · exact class_17_49151.subclass_20_311295
        · exact class_17_49151.subclass_20_835583
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 180223) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 180223) ?_ ?_
        · exact class_17_49151.subclass_20_180223
        · exact class_17_49151.subclass_20_704511
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 442367) ?_ ?_
        · exact class_17_49151.subclass_20_442367
        · exact class_17_49151.subclass_20_966655

end Collatz.Certificate
