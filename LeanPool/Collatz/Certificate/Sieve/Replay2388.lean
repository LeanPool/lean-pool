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

private theorem class_17_72703.subclass_20_72703 :
    boundedSieve 434 1000 4 20 72703 = true := by decide +kernel

private theorem class_17_72703.subclass_20_596991 :
    boundedSieve 434 1000 4 20 596991 = true := by decide +kernel

private theorem class_17_72703.subclass_20_334847 :
    boundedSieve 434 1000 4 20 334847 = true := by decide +kernel

private theorem class_17_72703.subclass_20_859135 :
    boundedSieve 434 1000 4 20 859135 = true := by decide +kernel

private theorem class_17_72703.subclass_20_203775 :
    boundedSieve 434 1000 4 20 203775 = true := by decide +kernel

private theorem class_17_72703.subclass_20_728063 :
    boundedSieve 434 1000 4 20 728063 = true := by decide +kernel

private theorem class_17_72703.subclass_20_465919 :
    boundedSieve 434 1000 4 20 465919 = true := by decide +kernel

private theorem class_17_72703.subclass_20_990207 :
    boundedSieve 434 1000 4 20 990207 = true := by decide +kernel

theorem class_17_72703 :
    boundedSieve 434 1000 7 17 72703 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 72703) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 72703) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 72703) ?_ ?_
        · exact class_17_72703.subclass_20_72703
        · exact class_17_72703.subclass_20_596991
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 334847) ?_ ?_
        · exact class_17_72703.subclass_20_334847
        · exact class_17_72703.subclass_20_859135
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 203775) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 203775) ?_ ?_
        · exact class_17_72703.subclass_20_203775
        · exact class_17_72703.subclass_20_728063
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 465919) ?_ ?_
        · exact class_17_72703.subclass_20_465919
        · exact class_17_72703.subclass_20_990207

end Collatz.Certificate
