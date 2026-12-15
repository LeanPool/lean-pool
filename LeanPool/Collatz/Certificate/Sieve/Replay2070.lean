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

private theorem class_17_871.subclass_20_871 :
    boundedSieve 434 1000 4 20 871 = true := by decide +kernel

private theorem class_17_871.subclass_20_525159 :
    boundedSieve 434 1000 4 20 525159 = true := by decide +kernel

private theorem class_17_871.subclass_20_263015 :
    boundedSieve 434 1000 4 20 263015 = true := by decide +kernel

private theorem class_17_871.subclass_20_787303 :
    boundedSieve 434 1000 4 20 787303 = true := by decide +kernel

private theorem class_17_871.subclass_20_131943 :
    boundedSieve 434 1000 4 20 131943 = true := by decide +kernel

private theorem class_17_871.subclass_20_656231 :
    boundedSieve 434 1000 4 20 656231 = true := by decide +kernel

private theorem class_17_871.subclass_20_394087 :
    boundedSieve 434 1000 4 20 394087 = true := by decide +kernel

private theorem class_17_871.subclass_20_918375 :
    boundedSieve 434 1000 4 20 918375 = true := by decide +kernel

theorem class_17_871 :
    boundedSieve 434 1000 7 17 871 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 871) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 871) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 871) ?_ ?_
        · exact class_17_871.subclass_20_871
        · exact class_17_871.subclass_20_525159
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 263015) ?_ ?_
        · exact class_17_871.subclass_20_263015
        · exact class_17_871.subclass_20_787303
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 131943) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 131943) ?_ ?_
        · exact class_17_871.subclass_20_131943
        · exact class_17_871.subclass_20_656231
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 394087) ?_ ?_
        · exact class_17_871.subclass_20_394087
        · exact class_17_871.subclass_20_918375

end Collatz.Certificate
