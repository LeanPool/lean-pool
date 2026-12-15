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

private theorem class_17_87279.subclass_20_87279 :
    boundedSieve 434 1000 4 20 87279 = true := by decide +kernel

private theorem class_17_87279.subclass_20_611567 :
    boundedSieve 434 1000 4 20 611567 = true := by decide +kernel

private theorem class_17_87279.subclass_20_349423 :
    boundedSieve 434 1000 4 20 349423 = true := by decide +kernel

private theorem class_17_87279.subclass_20_873711 :
    boundedSieve 434 1000 4 20 873711 = true := by decide +kernel

private theorem class_17_87279.subclass_20_218351 :
    boundedSieve 434 1000 4 20 218351 = true := by decide +kernel

private theorem class_17_87279.subclass_20_742639 :
    boundedSieve 434 1000 4 20 742639 = true := by decide +kernel

private theorem class_17_87279.subclass_20_480495 :
    boundedSieve 434 1000 4 20 480495 = true := by decide +kernel

private theorem class_17_87279.subclass_20_1004783 :
    boundedSieve 434 1000 4 20 1004783 = true := by decide +kernel

theorem class_17_87279 :
    boundedSieve 434 1000 7 17 87279 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 87279) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 87279) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 87279) ?_ ?_
        · exact class_17_87279.subclass_20_87279
        · exact class_17_87279.subclass_20_611567
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 349423) ?_ ?_
        · exact class_17_87279.subclass_20_349423
        · exact class_17_87279.subclass_20_873711
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 218351) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 218351) ?_ ?_
        · exact class_17_87279.subclass_20_218351
        · exact class_17_87279.subclass_20_742639
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 480495) ?_ ?_
        · exact class_17_87279.subclass_20_480495
        · exact class_17_87279.subclass_20_1004783

end Collatz.Certificate
