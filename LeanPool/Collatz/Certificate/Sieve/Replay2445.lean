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

private theorem class_17_8191.subclass_20_8191 :
    boundedSieve 434 1000 4 20 8191 = true := by decide +kernel

private theorem class_17_8191.subclass_20_532479 :
    boundedSieve 434 1000 4 20 532479 = true := by decide +kernel

private theorem class_17_8191.subclass_20_270335 :
    boundedSieve 434 1000 4 20 270335 = true := by decide +kernel

private theorem class_17_8191.subclass_20_794623 :
    boundedSieve 434 1000 4 20 794623 = true := by decide +kernel

private theorem class_17_8191.subclass_20_139263 :
    boundedSieve 434 1000 4 20 139263 = true := by decide +kernel

private theorem class_17_8191.subclass_20_663551 :
    boundedSieve 434 1000 4 20 663551 = true := by decide +kernel

private theorem class_17_8191.subclass_20_401407 :
    boundedSieve 434 1000 4 20 401407 = true := by decide +kernel

private theorem class_17_8191.subclass_20_925695 :
    boundedSieve 434 1000 4 20 925695 = true := by decide +kernel

theorem class_17_8191 :
    boundedSieve 434 1000 7 17 8191 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 8191) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 8191) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 8191) ?_ ?_
        · exact class_17_8191.subclass_20_8191
        · exact class_17_8191.subclass_20_532479
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 270335) ?_ ?_
        · exact class_17_8191.subclass_20_270335
        · exact class_17_8191.subclass_20_794623
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 139263) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 139263) ?_ ?_
        · exact class_17_8191.subclass_20_139263
        · exact class_17_8191.subclass_20_663551
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 401407) ?_ ?_
        · exact class_17_8191.subclass_20_401407
        · exact class_17_8191.subclass_20_925695

end Collatz.Certificate
