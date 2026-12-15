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

private theorem class_17_80383.subclass_20_80383 :
    boundedSieve 434 1000 4 20 80383 = true := by decide +kernel

private theorem class_17_80383.subclass_20_604671 :
    boundedSieve 434 1000 4 20 604671 = true := by decide +kernel

private theorem class_17_80383.subclass_20_342527 :
    boundedSieve 434 1000 4 20 342527 = true := by decide +kernel

private theorem class_17_80383.subclass_20_866815 :
    boundedSieve 434 1000 4 20 866815 = true := by decide +kernel

private theorem class_17_80383.subclass_20_211455 :
    boundedSieve 434 1000 4 20 211455 = true := by decide +kernel

private theorem class_17_80383.subclass_20_735743 :
    boundedSieve 434 1000 4 20 735743 = true := by decide +kernel

private theorem class_17_80383.subclass_20_473599 :
    boundedSieve 434 1000 4 20 473599 = true := by decide +kernel

private theorem class_17_80383.subclass_20_997887 :
    boundedSieve 434 1000 4 20 997887 = true := by decide +kernel

theorem class_17_80383 :
    boundedSieve 434 1000 7 17 80383 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 80383) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 80383) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 80383) ?_ ?_
        · exact class_17_80383.subclass_20_80383
        · exact class_17_80383.subclass_20_604671
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 342527) ?_ ?_
        · exact class_17_80383.subclass_20_342527
        · exact class_17_80383.subclass_20_866815
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 211455) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 211455) ?_ ?_
        · exact class_17_80383.subclass_20_211455
        · exact class_17_80383.subclass_20_735743
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 473599) ?_ ?_
        · exact class_17_80383.subclass_20_473599
        · exact class_17_80383.subclass_20_997887

end Collatz.Certificate
