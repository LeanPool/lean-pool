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

private theorem class_17_126975.subclass_20_126975 :
    boundedSieve 434 1000 4 20 126975 = true := by decide +kernel

private theorem class_17_126975.subclass_20_651263 :
    boundedSieve 434 1000 4 20 651263 = true := by decide +kernel

private theorem class_17_126975.subclass_20_389119 :
    boundedSieve 434 1000 4 20 389119 = true := by decide +kernel

private theorem class_17_126975.subclass_20_913407 :
    boundedSieve 434 1000 4 20 913407 = true := by decide +kernel

private theorem class_17_126975.subclass_20_258047 :
    boundedSieve 434 1000 4 20 258047 = true := by decide +kernel

private theorem class_17_126975.subclass_20_782335 :
    boundedSieve 434 1000 4 20 782335 = true := by decide +kernel

private theorem class_17_126975.subclass_20_520191 :
    boundedSieve 434 1000 4 20 520191 = true := by decide +kernel

private theorem class_17_126975.subclass_20_1044479 :
    boundedSieve 434 1000 4 20 1044479 = true := by decide +kernel

theorem class_17_126975 :
    boundedSieve 434 1000 7 17 126975 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 126975) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 126975) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 126975) ?_ ?_
        · exact class_17_126975.subclass_20_126975
        · exact class_17_126975.subclass_20_651263
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 389119) ?_ ?_
        · exact class_17_126975.subclass_20_389119
        · exact class_17_126975.subclass_20_913407
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 258047) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 258047) ?_ ?_
        · exact class_17_126975.subclass_20_258047
        · exact class_17_126975.subclass_20_782335
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 520191) ?_ ?_
        · exact class_17_126975.subclass_20_520191
        · exact class_17_126975.subclass_20_1044479

end Collatz.Certificate
