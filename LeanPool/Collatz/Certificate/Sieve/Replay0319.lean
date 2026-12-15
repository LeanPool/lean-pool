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

private theorem class_17_109695.subclass_20_109695 :
    boundedSieve 434 1000 4 20 109695 = true := by decide +kernel

private theorem class_17_109695.subclass_20_633983 :
    boundedSieve 434 1000 4 20 633983 = true := by decide +kernel

private theorem class_17_109695.subclass_20_371839 :
    boundedSieve 434 1000 4 20 371839 = true := by decide +kernel

private theorem class_17_109695.subclass_20_896127 :
    boundedSieve 434 1000 4 20 896127 = true := by decide +kernel

private theorem class_17_109695.subclass_20_240767 :
    boundedSieve 434 1000 4 20 240767 = true := by decide +kernel

private theorem class_17_109695.subclass_20_765055 :
    boundedSieve 434 1000 4 20 765055 = true := by decide +kernel

private theorem class_17_109695.subclass_20_502911 :
    boundedSieve 434 1000 4 20 502911 = true := by decide +kernel

private theorem class_17_109695.subclass_20_1027199 :
    boundedSieve 434 1000 4 20 1027199 = true := by decide +kernel

theorem class_17_109695 :
    boundedSieve 434 1000 7 17 109695 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 109695) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 109695) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 109695) ?_ ?_
        · exact class_17_109695.subclass_20_109695
        · exact class_17_109695.subclass_20_633983
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 371839) ?_ ?_
        · exact class_17_109695.subclass_20_371839
        · exact class_17_109695.subclass_20_896127
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 240767) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 240767) ?_ ?_
        · exact class_17_109695.subclass_20_240767
        · exact class_17_109695.subclass_20_765055
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 502911) ?_ ?_
        · exact class_17_109695.subclass_20_502911
        · exact class_17_109695.subclass_20_1027199

end Collatz.Certificate
