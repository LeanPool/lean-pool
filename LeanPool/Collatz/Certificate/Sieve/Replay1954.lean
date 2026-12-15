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

private theorem class_17_50971.subclass_20_50971 :
    boundedSieve 434 1000 4 20 50971 = true := by decide +kernel

private theorem class_17_50971.subclass_20_575259 :
    boundedSieve 434 1000 4 20 575259 = true := by decide +kernel

private theorem class_17_50971.subclass_20_313115 :
    boundedSieve 434 1000 4 20 313115 = true := by decide +kernel

private theorem class_17_50971.subclass_20_837403 :
    boundedSieve 434 1000 4 20 837403 = true := by decide +kernel

private theorem class_17_50971.subclass_20_182043 :
    boundedSieve 434 1000 4 20 182043 = true := by decide +kernel

private theorem class_17_50971.subclass_20_706331 :
    boundedSieve 434 1000 4 20 706331 = true := by decide +kernel

private theorem class_17_50971.subclass_20_444187 :
    boundedSieve 434 1000 4 20 444187 = true := by decide +kernel

private theorem class_17_50971.subclass_20_968475 :
    boundedSieve 434 1000 4 20 968475 = true := by decide +kernel

theorem class_17_50971 :
    boundedSieve 434 1000 7 17 50971 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 50971) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 50971) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 50971) ?_ ?_
        · exact class_17_50971.subclass_20_50971
        · exact class_17_50971.subclass_20_575259
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 313115) ?_ ?_
        · exact class_17_50971.subclass_20_313115
        · exact class_17_50971.subclass_20_837403
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 182043) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 182043) ?_ ?_
        · exact class_17_50971.subclass_20_182043
        · exact class_17_50971.subclass_20_706331
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 444187) ?_ ?_
        · exact class_17_50971.subclass_20_444187
        · exact class_17_50971.subclass_20_968475

end Collatz.Certificate
