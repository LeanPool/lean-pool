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

private theorem class_17_108543.subclass_20_108543 :
    boundedSieve 434 1000 4 20 108543 = true := by decide +kernel

private theorem class_17_108543.subclass_20_632831 :
    boundedSieve 434 1000 4 20 632831 = true := by decide +kernel

private theorem class_17_108543.subclass_20_370687 :
    boundedSieve 434 1000 4 20 370687 = true := by decide +kernel

private theorem class_17_108543.subclass_20_894975 :
    boundedSieve 434 1000 4 20 894975 = true := by decide +kernel

private theorem class_17_108543.subclass_20_239615 :
    boundedSieve 434 1000 4 20 239615 = true := by decide +kernel

private theorem class_17_108543.subclass_20_763903 :
    boundedSieve 434 1000 4 20 763903 = true := by decide +kernel

private theorem class_17_108543.subclass_20_501759 :
    boundedSieve 434 1000 4 20 501759 = true := by decide +kernel

private theorem class_17_108543.subclass_20_1026047 :
    boundedSieve 434 1000 4 20 1026047 = true := by decide +kernel

theorem class_17_108543 :
    boundedSieve 434 1000 7 17 108543 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 108543) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 108543) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 108543) ?_ ?_
        · exact class_17_108543.subclass_20_108543
        · exact class_17_108543.subclass_20_632831
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 370687) ?_ ?_
        · exact class_17_108543.subclass_20_370687
        · exact class_17_108543.subclass_20_894975
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 239615) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 239615) ?_ ?_
        · exact class_17_108543.subclass_20_239615
        · exact class_17_108543.subclass_20_763903
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 501759) ?_ ?_
        · exact class_17_108543.subclass_20_501759
        · exact class_17_108543.subclass_20_1026047

end Collatz.Certificate
