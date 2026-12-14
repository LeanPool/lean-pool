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

private theorem class_17_53247.subclass_20_53247 :
    boundedSieve 434 1000 4 20 53247 = true := by decide +kernel

private theorem class_17_53247.subclass_20_577535 :
    boundedSieve 434 1000 4 20 577535 = true := by decide +kernel

private theorem class_17_53247.subclass_20_315391 :
    boundedSieve 434 1000 4 20 315391 = true := by decide +kernel

private theorem class_17_53247.subclass_20_839679 :
    boundedSieve 434 1000 4 20 839679 = true := by decide +kernel

private theorem class_17_53247.subclass_20_184319 :
    boundedSieve 434 1000 4 20 184319 = true := by decide +kernel

private theorem class_17_53247.subclass_20_708607 :
    boundedSieve 434 1000 4 20 708607 = true := by decide +kernel

private theorem class_17_53247.subclass_20_446463 :
    boundedSieve 434 1000 4 20 446463 = true := by decide +kernel

private theorem class_17_53247.subclass_20_970751 :
    boundedSieve 434 1000 4 20 970751 = true := by decide +kernel

theorem class_17_53247 :
    boundedSieve 434 1000 7 17 53247 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 53247) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 53247) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 53247) ?_ ?_
        · exact class_17_53247.subclass_20_53247
        · exact class_17_53247.subclass_20_577535
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 315391) ?_ ?_
        · exact class_17_53247.subclass_20_315391
        · exact class_17_53247.subclass_20_839679
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 184319) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 184319) ?_ ?_
        · exact class_17_53247.subclass_20_184319
        · exact class_17_53247.subclass_20_708607
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 446463) ?_ ?_
        · exact class_17_53247.subclass_20_446463
        · exact class_17_53247.subclass_20_970751

end Collatz.Certificate
