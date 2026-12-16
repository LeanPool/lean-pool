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

private theorem class_17_42011.subclass_20_42011 :
    boundedSieve 434 1000 4 20 42011 = true := by decide +kernel

private theorem class_17_42011.subclass_20_566299 :
    boundedSieve 434 1000 4 20 566299 = true := by decide +kernel

private theorem class_17_42011.subclass_20_304155 :
    boundedSieve 434 1000 4 20 304155 = true := by decide +kernel

private theorem class_17_42011.subclass_20_828443 :
    boundedSieve 434 1000 4 20 828443 = true := by decide +kernel

private theorem class_17_42011.subclass_20_173083 :
    boundedSieve 434 1000 4 20 173083 = true := by decide +kernel

private theorem class_17_42011.subclass_20_697371 :
    boundedSieve 434 1000 4 20 697371 = true := by decide +kernel

private theorem class_17_42011.subclass_20_435227 :
    boundedSieve 434 1000 4 20 435227 = true := by decide +kernel

private theorem class_17_42011.subclass_20_959515 :
    boundedSieve 434 1000 4 20 959515 = true := by decide +kernel

theorem class_17_42011 :
    boundedSieve 434 1000 7 17 42011 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 42011) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 42011) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 42011) ?_ ?_
        · exact class_17_42011.subclass_20_42011
        · exact class_17_42011.subclass_20_566299
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 304155) ?_ ?_
        · exact class_17_42011.subclass_20_304155
        · exact class_17_42011.subclass_20_828443
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 173083) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 173083) ?_ ?_
        · exact class_17_42011.subclass_20_173083
        · exact class_17_42011.subclass_20_697371
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 435227) ?_ ?_
        · exact class_17_42011.subclass_20_435227
        · exact class_17_42011.subclass_20_959515

end Collatz.Certificate
