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

private theorem class_17_84863.subclass_20_84863 :
    boundedSieve 434 1000 4 20 84863 = true := by decide +kernel

private theorem class_17_84863.subclass_20_609151 :
    boundedSieve 434 1000 4 20 609151 = true := by decide +kernel

private theorem class_17_84863.subclass_20_347007 :
    boundedSieve 434 1000 4 20 347007 = true := by decide +kernel

private theorem class_17_84863.subclass_20_871295 :
    boundedSieve 434 1000 4 20 871295 = true := by decide +kernel

private theorem class_17_84863.subclass_20_215935 :
    boundedSieve 434 1000 4 20 215935 = true := by decide +kernel

private theorem class_17_84863.subclass_20_740223 :
    boundedSieve 434 1000 4 20 740223 = true := by decide +kernel

private theorem class_17_84863.subclass_20_478079 :
    boundedSieve 434 1000 4 20 478079 = true := by decide +kernel

private theorem class_17_84863.subclass_20_1002367 :
    boundedSieve 434 1000 4 20 1002367 = true := by decide +kernel

theorem class_17_84863 :
    boundedSieve 434 1000 7 17 84863 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 84863) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 84863) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 84863) ?_ ?_
        · exact class_17_84863.subclass_20_84863
        · exact class_17_84863.subclass_20_609151
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 347007) ?_ ?_
        · exact class_17_84863.subclass_20_347007
        · exact class_17_84863.subclass_20_871295
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 215935) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 215935) ?_ ?_
        · exact class_17_84863.subclass_20_215935
        · exact class_17_84863.subclass_20_740223
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 478079) ?_ ?_
        · exact class_17_84863.subclass_20_478079
        · exact class_17_84863.subclass_20_1002367

end Collatz.Certificate
