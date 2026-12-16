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

private theorem class_17_116895.subclass_20_116895 :
    boundedSieve 434 1000 4 20 116895 = true := by decide +kernel

private theorem class_17_116895.subclass_20_641183 :
    boundedSieve 434 1000 4 20 641183 = true := by decide +kernel

private theorem class_17_116895.subclass_20_379039 :
    boundedSieve 434 1000 4 20 379039 = true := by decide +kernel

private theorem class_17_116895.subclass_20_903327 :
    boundedSieve 434 1000 4 20 903327 = true := by decide +kernel

private theorem class_17_116895.subclass_20_247967 :
    boundedSieve 434 1000 4 20 247967 = true := by decide +kernel

private theorem class_17_116895.subclass_20_772255 :
    boundedSieve 434 1000 4 20 772255 = true := by decide +kernel

private theorem class_17_116895.subclass_20_510111 :
    boundedSieve 434 1000 4 20 510111 = true := by decide +kernel

private theorem class_17_116895.subclass_20_1034399 :
    boundedSieve 434 1000 4 20 1034399 = true := by decide +kernel

theorem class_17_116895 :
    boundedSieve 434 1000 7 17 116895 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 116895) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 116895) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 116895) ?_ ?_
        · exact class_17_116895.subclass_20_116895
        · exact class_17_116895.subclass_20_641183
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 379039) ?_ ?_
        · exact class_17_116895.subclass_20_379039
        · exact class_17_116895.subclass_20_903327
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 247967) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 247967) ?_ ?_
        · exact class_17_116895.subclass_20_247967
        · exact class_17_116895.subclass_20_772255
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 510111) ?_ ?_
        · exact class_17_116895.subclass_20_510111
        · exact class_17_116895.subclass_20_1034399

end Collatz.Certificate
