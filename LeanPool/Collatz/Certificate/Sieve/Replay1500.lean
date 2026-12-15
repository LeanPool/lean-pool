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

private theorem class_17_93823.subclass_20_93823 :
    boundedSieve 434 1000 4 20 93823 = true := by decide +kernel

private theorem class_17_93823.subclass_20_618111 :
    boundedSieve 434 1000 4 20 618111 = true := by decide +kernel

private theorem class_17_93823.subclass_20_355967 :
    boundedSieve 434 1000 4 20 355967 = true := by decide +kernel

private theorem class_17_93823.subclass_20_880255 :
    boundedSieve 434 1000 4 20 880255 = true := by decide +kernel

private theorem class_17_93823.subclass_20_224895 :
    boundedSieve 434 1000 4 20 224895 = true := by decide +kernel

private theorem class_17_93823.subclass_20_749183 :
    boundedSieve 434 1000 4 20 749183 = true := by decide +kernel

private theorem class_17_93823.subclass_20_487039 :
    boundedSieve 434 1000 4 20 487039 = true := by decide +kernel

private theorem class_17_93823.subclass_20_1011327 :
    boundedSieve 434 1000 4 20 1011327 = true := by decide +kernel

theorem class_17_93823 :
    boundedSieve 434 1000 7 17 93823 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 93823) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 93823) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 93823) ?_ ?_
        · exact class_17_93823.subclass_20_93823
        · exact class_17_93823.subclass_20_618111
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 355967) ?_ ?_
        · exact class_17_93823.subclass_20_355967
        · exact class_17_93823.subclass_20_880255
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 224895) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 224895) ?_ ?_
        · exact class_17_93823.subclass_20_224895
        · exact class_17_93823.subclass_20_749183
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 487039) ?_ ?_
        · exact class_17_93823.subclass_20_487039
        · exact class_17_93823.subclass_20_1011327

end Collatz.Certificate
