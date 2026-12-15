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

private theorem class_17_82559.subclass_20_82559 :
    boundedSieve 434 1000 4 20 82559 = true := by decide +kernel

private theorem class_17_82559.subclass_20_606847 :
    boundedSieve 434 1000 4 20 606847 = true := by decide +kernel

private theorem class_17_82559.subclass_20_344703 :
    boundedSieve 434 1000 4 20 344703 = true := by decide +kernel

private theorem class_17_82559.subclass_20_868991 :
    boundedSieve 434 1000 4 20 868991 = true := by decide +kernel

private theorem class_17_82559.subclass_20_213631 :
    boundedSieve 434 1000 4 20 213631 = true := by decide +kernel

private theorem class_17_82559.subclass_20_737919 :
    boundedSieve 434 1000 4 20 737919 = true := by decide +kernel

private theorem class_17_82559.subclass_20_475775 :
    boundedSieve 434 1000 4 20 475775 = true := by decide +kernel

private theorem class_17_82559.subclass_20_1000063 :
    boundedSieve 434 1000 4 20 1000063 = true := by decide +kernel

theorem class_17_82559 :
    boundedSieve 434 1000 7 17 82559 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 82559) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 82559) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 82559) ?_ ?_
        · exact class_17_82559.subclass_20_82559
        · exact class_17_82559.subclass_20_606847
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 344703) ?_ ?_
        · exact class_17_82559.subclass_20_344703
        · exact class_17_82559.subclass_20_868991
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 213631) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 213631) ?_ ?_
        · exact class_17_82559.subclass_20_213631
        · exact class_17_82559.subclass_20_737919
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 475775) ?_ ?_
        · exact class_17_82559.subclass_20_475775
        · exact class_17_82559.subclass_20_1000063

end Collatz.Certificate
