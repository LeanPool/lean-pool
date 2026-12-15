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

private theorem class_17_27647.subclass_20_27647 :
    boundedSieve 434 1000 4 20 27647 = true := by decide +kernel

private theorem class_17_27647.subclass_20_551935 :
    boundedSieve 434 1000 4 20 551935 = true := by decide +kernel

private theorem class_17_27647.subclass_20_289791 :
    boundedSieve 434 1000 4 20 289791 = true := by decide +kernel

private theorem class_17_27647.subclass_20_814079 :
    boundedSieve 434 1000 4 20 814079 = true := by decide +kernel

private theorem class_17_27647.subclass_20_158719 :
    boundedSieve 434 1000 4 20 158719 = true := by decide +kernel

private theorem class_17_27647.subclass_20_683007 :
    boundedSieve 434 1000 4 20 683007 = true := by decide +kernel

private theorem class_17_27647.subclass_20_420863 :
    boundedSieve 434 1000 4 20 420863 = true := by decide +kernel

private theorem class_17_27647.subclass_20_945151 :
    boundedSieve 434 1000 4 20 945151 = true := by decide +kernel

theorem class_17_27647 :
    boundedSieve 434 1000 7 17 27647 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 27647) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 27647) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 27647) ?_ ?_
        · exact class_17_27647.subclass_20_27647
        · exact class_17_27647.subclass_20_551935
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 289791) ?_ ?_
        · exact class_17_27647.subclass_20_289791
        · exact class_17_27647.subclass_20_814079
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 158719) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 158719) ?_ ?_
        · exact class_17_27647.subclass_20_158719
        · exact class_17_27647.subclass_20_683007
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 420863) ?_ ?_
        · exact class_17_27647.subclass_20_420863
        · exact class_17_27647.subclass_20_945151

end Collatz.Certificate
