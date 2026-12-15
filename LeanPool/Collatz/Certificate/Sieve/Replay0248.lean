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

private theorem class_17_49263.subclass_20_49263 :
    boundedSieve 434 1000 4 20 49263 = true := by decide +kernel

private theorem class_17_49263.subclass_20_573551 :
    boundedSieve 434 1000 4 20 573551 = true := by decide +kernel

private theorem class_17_49263.subclass_20_311407 :
    boundedSieve 434 1000 4 20 311407 = true := by decide +kernel

private theorem class_17_49263.subclass_20_835695 :
    boundedSieve 434 1000 4 20 835695 = true := by decide +kernel

private theorem class_17_49263.subclass_20_180335 :
    boundedSieve 434 1000 4 20 180335 = true := by decide +kernel

private theorem class_17_49263.subclass_20_704623 :
    boundedSieve 434 1000 4 20 704623 = true := by decide +kernel

private theorem class_17_49263.subclass_20_442479 :
    boundedSieve 434 1000 4 20 442479 = true := by decide +kernel

private theorem class_17_49263.subclass_20_966767 :
    boundedSieve 434 1000 4 20 966767 = true := by decide +kernel

theorem class_17_49263 :
    boundedSieve 434 1000 7 17 49263 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 49263) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 49263) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 49263) ?_ ?_
        · exact class_17_49263.subclass_20_49263
        · exact class_17_49263.subclass_20_573551
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 311407) ?_ ?_
        · exact class_17_49263.subclass_20_311407
        · exact class_17_49263.subclass_20_835695
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 180335) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 180335) ?_ ?_
        · exact class_17_49263.subclass_20_180335
        · exact class_17_49263.subclass_20_704623
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 442479) ?_ ?_
        · exact class_17_49263.subclass_20_442479
        · exact class_17_49263.subclass_20_966767

end Collatz.Certificate
