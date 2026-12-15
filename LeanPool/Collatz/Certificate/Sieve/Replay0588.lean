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

private theorem class_17_17647.subclass_20_17647 :
    boundedSieve 434 1000 4 20 17647 = true := by decide +kernel

private theorem class_17_17647.subclass_20_541935 :
    boundedSieve 434 1000 4 20 541935 = true := by decide +kernel

private theorem class_17_17647.subclass_20_279791 :
    boundedSieve 434 1000 4 20 279791 = true := by decide +kernel

private theorem class_17_17647.subclass_20_804079 :
    boundedSieve 434 1000 4 20 804079 = true := by decide +kernel

private theorem class_17_17647.subclass_20_148719 :
    boundedSieve 434 1000 4 20 148719 = true := by decide +kernel

private theorem class_17_17647.subclass_20_673007 :
    boundedSieve 434 1000 4 20 673007 = true := by decide +kernel

private theorem class_17_17647.subclass_20_410863 :
    boundedSieve 434 1000 4 20 410863 = true := by decide +kernel

private theorem class_17_17647.subclass_20_935151 :
    boundedSieve 434 1000 4 20 935151 = true := by decide +kernel

theorem class_17_17647 :
    boundedSieve 434 1000 7 17 17647 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 17647) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 17647) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 17647) ?_ ?_
        · exact class_17_17647.subclass_20_17647
        · exact class_17_17647.subclass_20_541935
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 279791) ?_ ?_
        · exact class_17_17647.subclass_20_279791
        · exact class_17_17647.subclass_20_804079
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 148719) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 148719) ?_ ?_
        · exact class_17_17647.subclass_20_148719
        · exact class_17_17647.subclass_20_673007
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 410863) ?_ ?_
        · exact class_17_17647.subclass_20_410863
        · exact class_17_17647.subclass_20_935151

end Collatz.Certificate
