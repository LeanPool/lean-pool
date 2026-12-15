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

private theorem class_17_38683.subclass_20_38683 :
    boundedSieve 434 1000 4 20 38683 = true := by decide +kernel

private theorem class_17_38683.subclass_20_562971 :
    boundedSieve 434 1000 4 20 562971 = true := by decide +kernel

private theorem class_17_38683.subclass_20_300827 :
    boundedSieve 434 1000 4 20 300827 = true := by decide +kernel

private theorem class_17_38683.subclass_20_825115 :
    boundedSieve 434 1000 4 20 825115 = true := by decide +kernel

private theorem class_17_38683.subclass_20_169755 :
    boundedSieve 434 1000 4 20 169755 = true := by decide +kernel

private theorem class_17_38683.subclass_20_694043 :
    boundedSieve 434 1000 4 20 694043 = true := by decide +kernel

private theorem class_17_38683.subclass_20_431899 :
    boundedSieve 434 1000 4 20 431899 = true := by decide +kernel

private theorem class_17_38683.subclass_20_956187 :
    boundedSieve 434 1000 4 20 956187 = true := by decide +kernel

theorem class_17_38683 :
    boundedSieve 434 1000 7 17 38683 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 38683) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 38683) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 38683) ?_ ?_
        · exact class_17_38683.subclass_20_38683
        · exact class_17_38683.subclass_20_562971
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 300827) ?_ ?_
        · exact class_17_38683.subclass_20_300827
        · exact class_17_38683.subclass_20_825115
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 169755) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 169755) ?_ ?_
        · exact class_17_38683.subclass_20_169755
        · exact class_17_38683.subclass_20_694043
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 431899) ?_ ?_
        · exact class_17_38683.subclass_20_431899
        · exact class_17_38683.subclass_20_956187

end Collatz.Certificate
