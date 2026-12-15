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

private theorem class_17_79871.subclass_20_79871 :
    boundedSieve 434 1000 4 20 79871 = true := by decide +kernel

private theorem class_17_79871.subclass_20_604159 :
    boundedSieve 434 1000 4 20 604159 = true := by decide +kernel

private theorem class_17_79871.subclass_20_342015 :
    boundedSieve 434 1000 4 20 342015 = true := by decide +kernel

private theorem class_17_79871.subclass_20_866303 :
    boundedSieve 434 1000 4 20 866303 = true := by decide +kernel

private theorem class_17_79871.subclass_20_210943 :
    boundedSieve 434 1000 4 20 210943 = true := by decide +kernel

private theorem class_17_79871.subclass_20_735231 :
    boundedSieve 434 1000 4 20 735231 = true := by decide +kernel

private theorem class_17_79871.subclass_20_473087 :
    boundedSieve 434 1000 4 20 473087 = true := by decide +kernel

private theorem class_17_79871.subclass_20_997375 :
    boundedSieve 434 1000 4 20 997375 = true := by decide +kernel

theorem class_17_79871 :
    boundedSieve 434 1000 7 17 79871 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 79871) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 79871) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 79871) ?_ ?_
        · exact class_17_79871.subclass_20_79871
        · exact class_17_79871.subclass_20_604159
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 342015) ?_ ?_
        · exact class_17_79871.subclass_20_342015
        · exact class_17_79871.subclass_20_866303
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 210943) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 210943) ?_ ?_
        · exact class_17_79871.subclass_20_210943
        · exact class_17_79871.subclass_20_735231
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 473087) ?_ ?_
        · exact class_17_79871.subclass_20_473087
        · exact class_17_79871.subclass_20_997375

end Collatz.Certificate
