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

private theorem class_17_73895.subclass_20_73895 :
    boundedSieve 434 1000 4 20 73895 = true := by decide +kernel

private theorem class_17_73895.subclass_20_598183 :
    boundedSieve 434 1000 4 20 598183 = true := by decide +kernel

private theorem class_17_73895.subclass_20_336039 :
    boundedSieve 434 1000 4 20 336039 = true := by decide +kernel

private theorem class_17_73895.subclass_20_860327 :
    boundedSieve 434 1000 4 20 860327 = true := by decide +kernel

private theorem class_17_73895.subclass_20_204967 :
    boundedSieve 434 1000 4 20 204967 = true := by decide +kernel

private theorem class_17_73895.subclass_20_729255 :
    boundedSieve 434 1000 4 20 729255 = true := by decide +kernel

private theorem class_17_73895.subclass_20_467111 :
    boundedSieve 434 1000 4 20 467111 = true := by decide +kernel

private theorem class_17_73895.subclass_20_991399 :
    boundedSieve 434 1000 4 20 991399 = true := by decide +kernel

theorem class_17_73895 :
    boundedSieve 434 1000 7 17 73895 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 73895) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 73895) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 73895) ?_ ?_
        · exact class_17_73895.subclass_20_73895
        · exact class_17_73895.subclass_20_598183
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 336039) ?_ ?_
        · exact class_17_73895.subclass_20_336039
        · exact class_17_73895.subclass_20_860327
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 204967) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 204967) ?_ ?_
        · exact class_17_73895.subclass_20_204967
        · exact class_17_73895.subclass_20_729255
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 467111) ?_ ?_
        · exact class_17_73895.subclass_20_467111
        · exact class_17_73895.subclass_20_991399

end Collatz.Certificate
