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

private theorem class_17_107967.subclass_20_107967 :
    boundedSieve 434 1000 4 20 107967 = true := by decide +kernel

private theorem class_17_107967.subclass_20_632255 :
    boundedSieve 434 1000 4 20 632255 = true := by decide +kernel

private theorem class_17_107967.subclass_20_370111 :
    boundedSieve 434 1000 4 20 370111 = true := by decide +kernel

private theorem class_17_107967.subclass_20_894399 :
    boundedSieve 434 1000 4 20 894399 = true := by decide +kernel

private theorem class_17_107967.subclass_20_239039 :
    boundedSieve 434 1000 4 20 239039 = true := by decide +kernel

private theorem class_17_107967.subclass_20_763327 :
    boundedSieve 434 1000 4 20 763327 = true := by decide +kernel

private theorem class_17_107967.subclass_20_501183 :
    boundedSieve 434 1000 4 20 501183 = true := by decide +kernel

private theorem class_17_107967.subclass_20_1025471 :
    boundedSieve 434 1000 4 20 1025471 = true := by decide +kernel

theorem class_17_107967 :
    boundedSieve 434 1000 7 17 107967 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 107967) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 107967) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 107967) ?_ ?_
        · exact class_17_107967.subclass_20_107967
        · exact class_17_107967.subclass_20_632255
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 370111) ?_ ?_
        · exact class_17_107967.subclass_20_370111
        · exact class_17_107967.subclass_20_894399
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 239039) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 239039) ?_ ?_
        · exact class_17_107967.subclass_20_239039
        · exact class_17_107967.subclass_20_763327
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 501183) ?_ ?_
        · exact class_17_107967.subclass_20_501183
        · exact class_17_107967.subclass_20_1025471

end Collatz.Certificate
