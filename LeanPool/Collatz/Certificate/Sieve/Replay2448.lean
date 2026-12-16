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

private theorem class_17_106495.subclass_20_106495 :
    boundedSieve 434 1000 4 20 106495 = true := by decide +kernel

private theorem class_17_106495.subclass_20_630783 :
    boundedSieve 434 1000 4 20 630783 = true := by decide +kernel

private theorem class_17_106495.subclass_20_368639 :
    boundedSieve 434 1000 4 20 368639 = true := by decide +kernel

private theorem class_17_106495.subclass_20_892927 :
    boundedSieve 434 1000 4 20 892927 = true := by decide +kernel

private theorem class_17_106495.subclass_20_237567 :
    boundedSieve 434 1000 4 20 237567 = true := by decide +kernel

private theorem class_17_106495.subclass_20_761855 :
    boundedSieve 434 1000 4 20 761855 = true := by decide +kernel

private theorem class_17_106495.subclass_20_499711 :
    boundedSieve 434 1000 4 20 499711 = true := by decide +kernel

private theorem class_17_106495.subclass_20_1023999 :
    boundedSieve 434 1000 4 20 1023999 = true := by decide +kernel

theorem class_17_106495 :
    boundedSieve 434 1000 7 17 106495 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 106495) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 106495) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 106495) ?_ ?_
        · exact class_17_106495.subclass_20_106495
        · exact class_17_106495.subclass_20_630783
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 368639) ?_ ?_
        · exact class_17_106495.subclass_20_368639
        · exact class_17_106495.subclass_20_892927
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 237567) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 237567) ?_ ?_
        · exact class_17_106495.subclass_20_237567
        · exact class_17_106495.subclass_20_761855
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 499711) ?_ ?_
        · exact class_17_106495.subclass_20_499711
        · exact class_17_106495.subclass_20_1023999

end Collatz.Certificate
