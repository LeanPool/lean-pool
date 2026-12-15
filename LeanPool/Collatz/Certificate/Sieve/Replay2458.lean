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

private theorem class_17_98303.subclass_20_98303 :
    boundedSieve 434 1000 4 20 98303 = true := by decide +kernel

private theorem class_17_98303.subclass_20_622591 :
    boundedSieve 434 1000 4 20 622591 = true := by decide +kernel

private theorem class_17_98303.subclass_20_360447 :
    boundedSieve 434 1000 4 20 360447 = true := by decide +kernel

private theorem class_17_98303.subclass_20_884735 :
    boundedSieve 434 1000 4 20 884735 = true := by decide +kernel

private theorem class_17_98303.subclass_20_229375 :
    boundedSieve 434 1000 4 20 229375 = true := by decide +kernel

private theorem class_17_98303.subclass_20_753663 :
    boundedSieve 434 1000 4 20 753663 = true := by decide +kernel

private theorem class_17_98303.subclass_20_491519 :
    boundedSieve 434 1000 4 20 491519 = true := by decide +kernel

private theorem class_17_98303.subclass_20_1015807 :
    boundedSieve 434 1000 4 20 1015807 = true := by decide +kernel

theorem class_17_98303 :
    boundedSieve 434 1000 7 17 98303 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 98303) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 98303) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 98303) ?_ ?_
        · exact class_17_98303.subclass_20_98303
        · exact class_17_98303.subclass_20_622591
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 360447) ?_ ?_
        · exact class_17_98303.subclass_20_360447
        · exact class_17_98303.subclass_20_884735
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 229375) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 229375) ?_ ?_
        · exact class_17_98303.subclass_20_229375
        · exact class_17_98303.subclass_20_753663
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 491519) ?_ ?_
        · exact class_17_98303.subclass_20_491519
        · exact class_17_98303.subclass_20_1015807

end Collatz.Certificate
