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

private theorem class_17_107007.subclass_20_107007 :
    boundedSieve 434 1000 4 20 107007 = true := by decide +kernel

private theorem class_17_107007.subclass_20_631295 :
    boundedSieve 434 1000 4 20 631295 = true := by decide +kernel

private theorem class_17_107007.subclass_20_369151 :
    boundedSieve 434 1000 4 20 369151 = true := by decide +kernel

private theorem class_17_107007.subclass_20_893439 :
    boundedSieve 434 1000 4 20 893439 = true := by decide +kernel

private theorem class_17_107007.subclass_20_238079 :
    boundedSieve 434 1000 4 20 238079 = true := by decide +kernel

private theorem class_17_107007.subclass_20_762367 :
    boundedSieve 434 1000 4 20 762367 = true := by decide +kernel

private theorem class_17_107007.subclass_20_500223 :
    boundedSieve 434 1000 4 20 500223 = true := by decide +kernel

private theorem class_17_107007.subclass_20_1024511 :
    boundedSieve 434 1000 4 20 1024511 = true := by decide +kernel

theorem class_17_107007 :
    boundedSieve 434 1000 7 17 107007 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 107007) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 107007) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 107007) ?_ ?_
        · exact class_17_107007.subclass_20_107007
        · exact class_17_107007.subclass_20_631295
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 369151) ?_ ?_
        · exact class_17_107007.subclass_20_369151
        · exact class_17_107007.subclass_20_893439
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 238079) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 238079) ?_ ?_
        · exact class_17_107007.subclass_20_238079
        · exact class_17_107007.subclass_20_762367
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 500223) ?_ ?_
        · exact class_17_107007.subclass_20_500223
        · exact class_17_107007.subclass_20_1024511

end Collatz.Certificate
