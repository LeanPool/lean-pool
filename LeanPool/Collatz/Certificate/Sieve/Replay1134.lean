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

private theorem class_17_59871.subclass_20_59871 :
    boundedSieve 434 1000 4 20 59871 = true := by decide +kernel

private theorem class_17_59871.subclass_20_584159 :
    boundedSieve 434 1000 4 20 584159 = true := by decide +kernel

private theorem class_17_59871.subclass_20_322015 :
    boundedSieve 434 1000 4 20 322015 = true := by decide +kernel

private theorem class_17_59871.subclass_20_846303 :
    boundedSieve 434 1000 4 20 846303 = true := by decide +kernel

private theorem class_17_59871.subclass_20_190943 :
    boundedSieve 434 1000 4 20 190943 = true := by decide +kernel

private theorem class_17_59871.subclass_20_715231 :
    boundedSieve 434 1000 4 20 715231 = true := by decide +kernel

private theorem class_17_59871.subclass_20_453087 :
    boundedSieve 434 1000 4 20 453087 = true := by decide +kernel

private theorem class_17_59871.subclass_20_977375 :
    boundedSieve 434 1000 4 20 977375 = true := by decide +kernel

theorem class_17_59871 :
    boundedSieve 434 1000 7 17 59871 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 59871) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 59871) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 59871) ?_ ?_
        · exact class_17_59871.subclass_20_59871
        · exact class_17_59871.subclass_20_584159
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 322015) ?_ ?_
        · exact class_17_59871.subclass_20_322015
        · exact class_17_59871.subclass_20_846303
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 190943) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 190943) ?_ ?_
        · exact class_17_59871.subclass_20_190943
        · exact class_17_59871.subclass_20_715231
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 453087) ?_ ?_
        · exact class_17_59871.subclass_20_453087
        · exact class_17_59871.subclass_20_977375

end Collatz.Certificate
