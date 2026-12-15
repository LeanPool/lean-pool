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

private theorem class_17_45807.subclass_20_45807 :
    boundedSieve 434 1000 4 20 45807 = true := by decide +kernel

private theorem class_17_45807.subclass_20_570095 :
    boundedSieve 434 1000 4 20 570095 = true := by decide +kernel

private theorem class_17_45807.subclass_20_307951 :
    boundedSieve 434 1000 4 20 307951 = true := by decide +kernel

private theorem class_17_45807.subclass_20_832239 :
    boundedSieve 434 1000 4 20 832239 = true := by decide +kernel

private theorem class_17_45807.subclass_20_176879 :
    boundedSieve 434 1000 4 20 176879 = true := by decide +kernel

private theorem class_17_45807.subclass_20_701167 :
    boundedSieve 434 1000 4 20 701167 = true := by decide +kernel

private theorem class_17_45807.subclass_20_439023 :
    boundedSieve 434 1000 4 20 439023 = true := by decide +kernel

private theorem class_17_45807.subclass_20_963311 :
    boundedSieve 434 1000 4 20 963311 = true := by decide +kernel

theorem class_17_45807 :
    boundedSieve 434 1000 7 17 45807 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 45807) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 45807) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 45807) ?_ ?_
        · exact class_17_45807.subclass_20_45807
        · exact class_17_45807.subclass_20_570095
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 307951) ?_ ?_
        · exact class_17_45807.subclass_20_307951
        · exact class_17_45807.subclass_20_832239
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 176879) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 176879) ?_ ?_
        · exact class_17_45807.subclass_20_176879
        · exact class_17_45807.subclass_20_701167
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 439023) ?_ ?_
        · exact class_17_45807.subclass_20_439023
        · exact class_17_45807.subclass_20_963311

end Collatz.Certificate
