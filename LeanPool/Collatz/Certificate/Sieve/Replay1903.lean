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

private theorem class_17_73471.subclass_20_73471 :
    boundedSieve 434 1000 4 20 73471 = true := by decide +kernel

private theorem class_17_73471.subclass_20_597759 :
    boundedSieve 434 1000 4 20 597759 = true := by decide +kernel

private theorem class_17_73471.subclass_20_335615 :
    boundedSieve 434 1000 4 20 335615 = true := by decide +kernel

private theorem class_17_73471.subclass_20_859903 :
    boundedSieve 434 1000 4 20 859903 = true := by decide +kernel

private theorem class_17_73471.subclass_20_204543 :
    boundedSieve 434 1000 4 20 204543 = true := by decide +kernel

private theorem class_17_73471.subclass_20_728831 :
    boundedSieve 434 1000 4 20 728831 = true := by decide +kernel

private theorem class_17_73471.subclass_20_466687 :
    boundedSieve 434 1000 4 20 466687 = true := by decide +kernel

private theorem class_17_73471.subclass_20_990975 :
    boundedSieve 434 1000 4 20 990975 = true := by decide +kernel

theorem class_17_73471 :
    boundedSieve 434 1000 7 17 73471 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 73471) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 73471) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 73471) ?_ ?_
        · exact class_17_73471.subclass_20_73471
        · exact class_17_73471.subclass_20_597759
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 335615) ?_ ?_
        · exact class_17_73471.subclass_20_335615
        · exact class_17_73471.subclass_20_859903
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 204543) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 204543) ?_ ?_
        · exact class_17_73471.subclass_20_204543
        · exact class_17_73471.subclass_20_728831
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 466687) ?_ ?_
        · exact class_17_73471.subclass_20_466687
        · exact class_17_73471.subclass_20_990975

end Collatz.Certificate
