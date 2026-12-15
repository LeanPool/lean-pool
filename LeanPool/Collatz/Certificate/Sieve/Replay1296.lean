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

private theorem class_17_81407.subclass_20_81407 :
    boundedSieve 434 1000 4 20 81407 = true := by decide +kernel

private theorem class_17_81407.subclass_20_605695 :
    boundedSieve 434 1000 4 20 605695 = true := by decide +kernel

private theorem class_17_81407.subclass_20_343551 :
    boundedSieve 434 1000 4 20 343551 = true := by decide +kernel

private theorem class_17_81407.subclass_20_867839 :
    boundedSieve 434 1000 4 20 867839 = true := by decide +kernel

private theorem class_17_81407.subclass_20_212479 :
    boundedSieve 434 1000 4 20 212479 = true := by decide +kernel

private theorem class_17_81407.subclass_20_736767 :
    boundedSieve 434 1000 4 20 736767 = true := by decide +kernel

private theorem class_17_81407.subclass_20_474623 :
    boundedSieve 434 1000 4 20 474623 = true := by decide +kernel

private theorem class_17_81407.subclass_20_998911 :
    boundedSieve 434 1000 4 20 998911 = true := by decide +kernel

theorem class_17_81407 :
    boundedSieve 434 1000 7 17 81407 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 81407) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 81407) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 81407) ?_ ?_
        · exact class_17_81407.subclass_20_81407
        · exact class_17_81407.subclass_20_605695
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 343551) ?_ ?_
        · exact class_17_81407.subclass_20_343551
        · exact class_17_81407.subclass_20_867839
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 212479) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 212479) ?_ ?_
        · exact class_17_81407.subclass_20_212479
        · exact class_17_81407.subclass_20_736767
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 474623) ?_ ?_
        · exact class_17_81407.subclass_20_474623
        · exact class_17_81407.subclass_20_998911

end Collatz.Certificate
