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

private theorem class_17_9663.subclass_20_9663 :
    boundedSieve 434 1000 4 20 9663 = true := by decide +kernel

private theorem class_17_9663.subclass_20_533951 :
    boundedSieve 434 1000 4 20 533951 = true := by decide +kernel

private theorem class_17_9663.subclass_20_271807 :
    boundedSieve 434 1000 4 20 271807 = true := by decide +kernel

private theorem class_17_9663.subclass_20_796095 :
    boundedSieve 434 1000 4 20 796095 = true := by decide +kernel

private theorem class_17_9663.subclass_20_140735 :
    boundedSieve 434 1000 4 20 140735 = true := by decide +kernel

private theorem class_17_9663.subclass_20_665023 :
    boundedSieve 434 1000 4 20 665023 = true := by decide +kernel

private theorem class_17_9663.subclass_20_402879 :
    boundedSieve 434 1000 4 20 402879 = true := by decide +kernel

private theorem class_17_9663.subclass_20_927167 :
    boundedSieve 434 1000 4 20 927167 = true := by decide +kernel

theorem class_17_9663 :
    boundedSieve 434 1000 7 17 9663 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 9663) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 9663) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 9663) ?_ ?_
        · exact class_17_9663.subclass_20_9663
        · exact class_17_9663.subclass_20_533951
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 271807) ?_ ?_
        · exact class_17_9663.subclass_20_271807
        · exact class_17_9663.subclass_20_796095
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 140735) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 140735) ?_ ?_
        · exact class_17_9663.subclass_20_140735
        · exact class_17_9663.subclass_20_665023
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 402879) ?_ ?_
        · exact class_17_9663.subclass_20_402879
        · exact class_17_9663.subclass_20_927167

end Collatz.Certificate
