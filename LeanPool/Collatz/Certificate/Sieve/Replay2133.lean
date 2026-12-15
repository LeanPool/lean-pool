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

private theorem class_17_28519.subclass_20_28519 :
    boundedSieve 434 1000 4 20 28519 = true := by decide +kernel

private theorem class_17_28519.subclass_20_552807 :
    boundedSieve 434 1000 4 20 552807 = true := by decide +kernel

private theorem class_17_28519.subclass_20_290663 :
    boundedSieve 434 1000 4 20 290663 = true := by decide +kernel

private theorem class_17_28519.subclass_20_814951 :
    boundedSieve 434 1000 4 20 814951 = true := by decide +kernel

private theorem class_17_28519.subclass_20_159591 :
    boundedSieve 434 1000 4 20 159591 = true := by decide +kernel

private theorem class_17_28519.subclass_20_683879 :
    boundedSieve 434 1000 4 20 683879 = true := by decide +kernel

private theorem class_17_28519.subclass_20_421735 :
    boundedSieve 434 1000 4 20 421735 = true := by decide +kernel

private theorem class_17_28519.subclass_20_946023 :
    boundedSieve 434 1000 4 20 946023 = true := by decide +kernel

theorem class_17_28519 :
    boundedSieve 434 1000 7 17 28519 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 28519) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 28519) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 28519) ?_ ?_
        · exact class_17_28519.subclass_20_28519
        · exact class_17_28519.subclass_20_552807
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 290663) ?_ ?_
        · exact class_17_28519.subclass_20_290663
        · exact class_17_28519.subclass_20_814951
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 159591) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 159591) ?_ ?_
        · exact class_17_28519.subclass_20_159591
        · exact class_17_28519.subclass_20_683879
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 421735) ?_ ?_
        · exact class_17_28519.subclass_20_421735
        · exact class_17_28519.subclass_20_946023

end Collatz.Certificate
