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

private theorem class_17_92159.subclass_20_92159 :
    boundedSieve 434 1000 4 20 92159 = true := by decide +kernel

private theorem class_17_92159.subclass_20_616447 :
    boundedSieve 434 1000 4 20 616447 = true := by decide +kernel

private theorem class_17_92159.subclass_20_354303 :
    boundedSieve 434 1000 4 20 354303 = true := by decide +kernel

private theorem class_17_92159.subclass_20_878591 :
    boundedSieve 434 1000 4 20 878591 = true := by decide +kernel

private theorem class_17_92159.subclass_20_223231 :
    boundedSieve 434 1000 4 20 223231 = true := by decide +kernel

private theorem class_17_92159.subclass_20_747519 :
    boundedSieve 434 1000 4 20 747519 = true := by decide +kernel

private theorem class_17_92159.subclass_20_485375 :
    boundedSieve 434 1000 4 20 485375 = true := by decide +kernel

private theorem class_17_92159.subclass_20_1009663 :
    boundedSieve 434 1000 4 20 1009663 = true := by decide +kernel

theorem class_17_92159 :
    boundedSieve 434 1000 7 17 92159 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 92159) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 92159) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 92159) ?_ ?_
        · exact class_17_92159.subclass_20_92159
        · exact class_17_92159.subclass_20_616447
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 354303) ?_ ?_
        · exact class_17_92159.subclass_20_354303
        · exact class_17_92159.subclass_20_878591
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 223231) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 223231) ?_ ?_
        · exact class_17_92159.subclass_20_223231
        · exact class_17_92159.subclass_20_747519
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 485375) ?_ ?_
        · exact class_17_92159.subclass_20_485375
        · exact class_17_92159.subclass_20_1009663

end Collatz.Certificate
