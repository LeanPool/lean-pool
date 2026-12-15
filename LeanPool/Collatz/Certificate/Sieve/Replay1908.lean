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

private theorem class_17_57087.subclass_20_57087 :
    boundedSieve 434 1000 4 20 57087 = true := by decide +kernel

private theorem class_17_57087.subclass_20_581375 :
    boundedSieve 434 1000 4 20 581375 = true := by decide +kernel

private theorem class_17_57087.subclass_20_319231 :
    boundedSieve 434 1000 4 20 319231 = true := by decide +kernel

private theorem class_17_57087.subclass_20_843519 :
    boundedSieve 434 1000 4 20 843519 = true := by decide +kernel

private theorem class_17_57087.subclass_20_188159 :
    boundedSieve 434 1000 4 20 188159 = true := by decide +kernel

private theorem class_17_57087.subclass_20_712447 :
    boundedSieve 434 1000 4 20 712447 = true := by decide +kernel

private theorem class_17_57087.subclass_20_450303 :
    boundedSieve 434 1000 4 20 450303 = true := by decide +kernel

private theorem class_17_57087.subclass_20_974591 :
    boundedSieve 434 1000 4 20 974591 = true := by decide +kernel

theorem class_17_57087 :
    boundedSieve 434 1000 7 17 57087 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 57087) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 57087) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 57087) ?_ ?_
        · exact class_17_57087.subclass_20_57087
        · exact class_17_57087.subclass_20_581375
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 319231) ?_ ?_
        · exact class_17_57087.subclass_20_319231
        · exact class_17_57087.subclass_20_843519
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 188159) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 188159) ?_ ?_
        · exact class_17_57087.subclass_20_188159
        · exact class_17_57087.subclass_20_712447
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 450303) ?_ ?_
        · exact class_17_57087.subclass_20_450303
        · exact class_17_57087.subclass_20_974591

end Collatz.Certificate
