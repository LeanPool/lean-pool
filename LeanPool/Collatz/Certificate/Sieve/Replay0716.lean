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

private theorem class_17_56575.subclass_20_56575 :
    boundedSieve 434 1000 4 20 56575 = true := by decide +kernel

private theorem class_17_56575.subclass_20_580863 :
    boundedSieve 434 1000 4 20 580863 = true := by decide +kernel

private theorem class_17_56575.subclass_20_318719 :
    boundedSieve 434 1000 4 20 318719 = true := by decide +kernel

private theorem class_17_56575.subclass_20_843007 :
    boundedSieve 434 1000 4 20 843007 = true := by decide +kernel

private theorem class_17_56575.subclass_20_187647 :
    boundedSieve 434 1000 4 20 187647 = true := by decide +kernel

private theorem class_17_56575.subclass_20_711935 :
    boundedSieve 434 1000 4 20 711935 = true := by decide +kernel

private theorem class_17_56575.subclass_20_449791 :
    boundedSieve 434 1000 4 20 449791 = true := by decide +kernel

private theorem class_17_56575.subclass_20_974079 :
    boundedSieve 434 1000 4 20 974079 = true := by decide +kernel

theorem class_17_56575 :
    boundedSieve 434 1000 7 17 56575 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 56575) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 56575) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 56575) ?_ ?_
        · exact class_17_56575.subclass_20_56575
        · exact class_17_56575.subclass_20_580863
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 318719) ?_ ?_
        · exact class_17_56575.subclass_20_318719
        · exact class_17_56575.subclass_20_843007
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 187647) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 187647) ?_ ?_
        · exact class_17_56575.subclass_20_187647
        · exact class_17_56575.subclass_20_711935
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 449791) ?_ ?_
        · exact class_17_56575.subclass_20_449791
        · exact class_17_56575.subclass_20_974079

end Collatz.Certificate
