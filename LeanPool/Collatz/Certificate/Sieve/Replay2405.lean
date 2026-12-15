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

private theorem class_17_18431.subclass_20_18431 :
    boundedSieve 434 1000 4 20 18431 = true := by decide +kernel

private theorem class_17_18431.subclass_20_542719 :
    boundedSieve 434 1000 4 20 542719 = true := by decide +kernel

private theorem class_17_18431.subclass_20_280575 :
    boundedSieve 434 1000 4 20 280575 = true := by decide +kernel

private theorem class_17_18431.subclass_20_804863 :
    boundedSieve 434 1000 4 20 804863 = true := by decide +kernel

private theorem class_17_18431.subclass_20_149503 :
    boundedSieve 434 1000 4 20 149503 = true := by decide +kernel

private theorem class_17_18431.subclass_20_673791 :
    boundedSieve 434 1000 4 20 673791 = true := by decide +kernel

private theorem class_17_18431.subclass_20_411647 :
    boundedSieve 434 1000 4 20 411647 = true := by decide +kernel

private theorem class_17_18431.subclass_20_935935 :
    boundedSieve 434 1000 4 20 935935 = true := by decide +kernel

theorem class_17_18431 :
    boundedSieve 434 1000 7 17 18431 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 18431) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 18431) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 18431) ?_ ?_
        · exact class_17_18431.subclass_20_18431
        · exact class_17_18431.subclass_20_542719
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 280575) ?_ ?_
        · exact class_17_18431.subclass_20_280575
        · exact class_17_18431.subclass_20_804863
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 149503) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 149503) ?_ ?_
        · exact class_17_18431.subclass_20_149503
        · exact class_17_18431.subclass_20_673791
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 411647) ?_ ?_
        · exact class_17_18431.subclass_20_411647
        · exact class_17_18431.subclass_20_935935

end Collatz.Certificate
