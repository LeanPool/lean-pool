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

private theorem class_17_28007.subclass_20_28007 :
    boundedSieve 434 1000 4 20 28007 = true := by decide +kernel

private theorem class_17_28007.subclass_20_552295 :
    boundedSieve 434 1000 4 20 552295 = true := by decide +kernel

private theorem class_17_28007.subclass_20_290151 :
    boundedSieve 434 1000 4 20 290151 = true := by decide +kernel

private theorem class_17_28007.subclass_20_814439 :
    boundedSieve 434 1000 4 20 814439 = true := by decide +kernel

private theorem class_17_28007.subclass_20_159079 :
    boundedSieve 434 1000 4 20 159079 = true := by decide +kernel

private theorem class_17_28007.subclass_20_683367 :
    boundedSieve 434 1000 4 20 683367 = true := by decide +kernel

private theorem class_17_28007.subclass_20_421223 :
    boundedSieve 434 1000 4 20 421223 = true := by decide +kernel

private theorem class_17_28007.subclass_20_945511 :
    boundedSieve 434 1000 4 20 945511 = true := by decide +kernel

theorem class_17_28007 :
    boundedSieve 434 1000 7 17 28007 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 28007) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 28007) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 28007) ?_ ?_
        · exact class_17_28007.subclass_20_28007
        · exact class_17_28007.subclass_20_552295
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 290151) ?_ ?_
        · exact class_17_28007.subclass_20_290151
        · exact class_17_28007.subclass_20_814439
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 159079) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 159079) ?_ ?_
        · exact class_17_28007.subclass_20_159079
        · exact class_17_28007.subclass_20_683367
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 421223) ?_ ?_
        · exact class_17_28007.subclass_20_421223
        · exact class_17_28007.subclass_20_945511

end Collatz.Certificate
