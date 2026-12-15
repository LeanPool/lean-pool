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

private theorem class_17_91695.subclass_20_91695 :
    boundedSieve 434 1000 4 20 91695 = true := by decide +kernel

private theorem class_17_91695.subclass_20_615983 :
    boundedSieve 434 1000 4 20 615983 = true := by decide +kernel

private theorem class_17_91695.subclass_20_353839 :
    boundedSieve 434 1000 4 20 353839 = true := by decide +kernel

private theorem class_17_91695.subclass_20_878127 :
    boundedSieve 434 1000 4 20 878127 = true := by decide +kernel

private theorem class_17_91695.subclass_20_222767 :
    boundedSieve 434 1000 4 20 222767 = true := by decide +kernel

private theorem class_17_91695.subclass_20_747055 :
    boundedSieve 434 1000 4 20 747055 = true := by decide +kernel

private theorem class_17_91695.subclass_20_484911 :
    boundedSieve 434 1000 4 20 484911 = true := by decide +kernel

private theorem class_17_91695.subclass_20_1009199 :
    boundedSieve 434 1000 4 20 1009199 = true := by decide +kernel

theorem class_17_91695 :
    boundedSieve 434 1000 7 17 91695 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 91695) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 91695) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 91695) ?_ ?_
        · exact class_17_91695.subclass_20_91695
        · exact class_17_91695.subclass_20_615983
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 353839) ?_ ?_
        · exact class_17_91695.subclass_20_353839
        · exact class_17_91695.subclass_20_878127
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 222767) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 222767) ?_ ?_
        · exact class_17_91695.subclass_20_222767
        · exact class_17_91695.subclass_20_747055
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 484911) ?_ ?_
        · exact class_17_91695.subclass_20_484911
        · exact class_17_91695.subclass_20_1009199

end Collatz.Certificate
