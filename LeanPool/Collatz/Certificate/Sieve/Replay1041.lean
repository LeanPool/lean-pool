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

private theorem class_17_96703.subclass_20_96703 :
    boundedSieve 434 1000 4 20 96703 = true := by decide +kernel

private theorem class_17_96703.subclass_20_620991 :
    boundedSieve 434 1000 4 20 620991 = true := by decide +kernel

private theorem class_17_96703.subclass_20_358847 :
    boundedSieve 434 1000 4 20 358847 = true := by decide +kernel

private theorem class_17_96703.subclass_20_883135 :
    boundedSieve 434 1000 4 20 883135 = true := by decide +kernel

private theorem class_17_96703.subclass_20_227775 :
    boundedSieve 434 1000 4 20 227775 = true := by decide +kernel

private theorem class_17_96703.subclass_20_752063 :
    boundedSieve 434 1000 4 20 752063 = true := by decide +kernel

private theorem class_17_96703.subclass_20_489919 :
    boundedSieve 434 1000 4 20 489919 = true := by decide +kernel

private theorem class_17_96703.subclass_20_1014207 :
    boundedSieve 434 1000 4 20 1014207 = true := by decide +kernel

theorem class_17_96703 :
    boundedSieve 434 1000 7 17 96703 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 96703) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 96703) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 96703) ?_ ?_
        · exact class_17_96703.subclass_20_96703
        · exact class_17_96703.subclass_20_620991
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 358847) ?_ ?_
        · exact class_17_96703.subclass_20_358847
        · exact class_17_96703.subclass_20_883135
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 227775) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 227775) ?_ ?_
        · exact class_17_96703.subclass_20_227775
        · exact class_17_96703.subclass_20_752063
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 489919) ?_ ?_
        · exact class_17_96703.subclass_20_489919
        · exact class_17_96703.subclass_20_1014207

end Collatz.Certificate
