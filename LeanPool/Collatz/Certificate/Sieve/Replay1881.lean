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

private theorem class_17_55039.subclass_20_55039 :
    boundedSieve 434 1000 4 20 55039 = true := by decide +kernel

private theorem class_17_55039.subclass_20_579327 :
    boundedSieve 434 1000 4 20 579327 = true := by decide +kernel

private theorem class_17_55039.subclass_20_317183 :
    boundedSieve 434 1000 4 20 317183 = true := by decide +kernel

private theorem class_17_55039.subclass_20_841471 :
    boundedSieve 434 1000 4 20 841471 = true := by decide +kernel

private theorem class_17_55039.subclass_20_186111 :
    boundedSieve 434 1000 4 20 186111 = true := by decide +kernel

private theorem class_17_55039.subclass_20_710399 :
    boundedSieve 434 1000 4 20 710399 = true := by decide +kernel

private theorem class_17_55039.subclass_20_448255 :
    boundedSieve 434 1000 4 20 448255 = true := by decide +kernel

private theorem class_17_55039.subclass_20_972543 :
    boundedSieve 434 1000 4 20 972543 = true := by decide +kernel

theorem class_17_55039 :
    boundedSieve 434 1000 7 17 55039 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 55039) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 55039) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 55039) ?_ ?_
        · exact class_17_55039.subclass_20_55039
        · exact class_17_55039.subclass_20_579327
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 317183) ?_ ?_
        · exact class_17_55039.subclass_20_317183
        · exact class_17_55039.subclass_20_841471
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 186111) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 186111) ?_ ?_
        · exact class_17_55039.subclass_20_186111
        · exact class_17_55039.subclass_20_710399
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 448255) ?_ ?_
        · exact class_17_55039.subclass_20_448255
        · exact class_17_55039.subclass_20_972543

end Collatz.Certificate
