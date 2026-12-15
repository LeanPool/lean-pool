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

private theorem class_17_18943.subclass_20_18943 :
    boundedSieve 434 1000 4 20 18943 = true := by decide +kernel

private theorem class_17_18943.subclass_20_543231 :
    boundedSieve 434 1000 4 20 543231 = true := by decide +kernel

private theorem class_17_18943.subclass_20_281087 :
    boundedSieve 434 1000 4 20 281087 = true := by decide +kernel

private theorem class_17_18943.subclass_20_805375 :
    boundedSieve 434 1000 4 20 805375 = true := by decide +kernel

private theorem class_17_18943.subclass_19_150015 :
    boundedSieve 434 1000 5 19 150015 = true := by decide +kernel

private theorem class_17_18943.subclass_20_412159 :
    boundedSieve 434 1000 4 20 412159 = true := by decide +kernel

private theorem class_17_18943.subclass_20_936447 :
    boundedSieve 434 1000 4 20 936447 = true := by decide +kernel

theorem class_17_18943 :
    boundedSieve 434 1000 7 17 18943 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 18943) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 18943) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 18943) ?_ ?_
        · exact class_17_18943.subclass_20_18943
        · exact class_17_18943.subclass_20_543231
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 281087) ?_ ?_
        · exact class_17_18943.subclass_20_281087
        · exact class_17_18943.subclass_20_805375
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 150015) ?_ ?_
      · exact class_17_18943.subclass_19_150015
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 412159) ?_ ?_
        · exact class_17_18943.subclass_20_412159
        · exact class_17_18943.subclass_20_936447

end Collatz.Certificate
