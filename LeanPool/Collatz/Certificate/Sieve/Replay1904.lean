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

private theorem class_17_40703.subclass_20_40703 :
    boundedSieve 434 1000 4 20 40703 = true := by decide +kernel

private theorem class_17_40703.subclass_20_564991 :
    boundedSieve 434 1000 4 20 564991 = true := by decide +kernel

private theorem class_17_40703.subclass_20_302847 :
    boundedSieve 434 1000 4 20 302847 = true := by decide +kernel

private theorem class_17_40703.subclass_20_827135 :
    boundedSieve 434 1000 4 20 827135 = true := by decide +kernel

private theorem class_17_40703.subclass_20_171775 :
    boundedSieve 434 1000 4 20 171775 = true := by decide +kernel

private theorem class_17_40703.subclass_20_696063 :
    boundedSieve 434 1000 4 20 696063 = true := by decide +kernel

private theorem class_17_40703.subclass_20_433919 :
    boundedSieve 434 1000 4 20 433919 = true := by decide +kernel

private theorem class_17_40703.subclass_20_958207 :
    boundedSieve 434 1000 4 20 958207 = true := by decide +kernel

theorem class_17_40703 :
    boundedSieve 434 1000 7 17 40703 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 40703) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 40703) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 40703) ?_ ?_
        · exact class_17_40703.subclass_20_40703
        · exact class_17_40703.subclass_20_564991
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 302847) ?_ ?_
        · exact class_17_40703.subclass_20_302847
        · exact class_17_40703.subclass_20_827135
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 171775) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 171775) ?_ ?_
        · exact class_17_40703.subclass_20_171775
        · exact class_17_40703.subclass_20_696063
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 433919) ?_ ?_
        · exact class_17_40703.subclass_20_433919
        · exact class_17_40703.subclass_20_958207

end Collatz.Certificate
