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

private theorem class_17_92671.subclass_19_92671 :
    boundedSieve 434 1000 5 19 92671 = true := by decide +kernel

private theorem class_17_92671.subclass_20_354815 :
    boundedSieve 434 1000 4 20 354815 = true := by decide +kernel

private theorem class_17_92671.subclass_20_879103 :
    boundedSieve 434 1000 4 20 879103 = true := by decide +kernel

private theorem class_17_92671.subclass_20_223743 :
    boundedSieve 434 1000 4 20 223743 = true := by decide +kernel

private theorem class_17_92671.subclass_20_748031 :
    boundedSieve 434 1000 4 20 748031 = true := by decide +kernel

private theorem class_17_92671.subclass_20_485887 :
    boundedSieve 434 1000 4 20 485887 = true := by decide +kernel

private theorem class_17_92671.subclass_20_1010175 :
    boundedSieve 434 1000 4 20 1010175 = true := by decide +kernel

theorem class_17_92671 :
    boundedSieve 434 1000 7 17 92671 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 92671) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 92671) ?_ ?_
      · exact class_17_92671.subclass_19_92671
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 354815) ?_ ?_
        · exact class_17_92671.subclass_20_354815
        · exact class_17_92671.subclass_20_879103
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 223743) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 223743) ?_ ?_
        · exact class_17_92671.subclass_20_223743
        · exact class_17_92671.subclass_20_748031
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 485887) ?_ ?_
        · exact class_17_92671.subclass_20_485887
        · exact class_17_92671.subclass_20_1010175

end Collatz.Certificate
