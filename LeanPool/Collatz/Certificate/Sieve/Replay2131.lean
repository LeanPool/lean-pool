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

private theorem class_17_44903.subclass_20_44903 :
    boundedSieve 434 1000 4 20 44903 = true := by decide +kernel

private theorem class_17_44903.subclass_20_569191 :
    boundedSieve 434 1000 4 20 569191 = true := by decide +kernel

private theorem class_17_44903.subclass_20_307047 :
    boundedSieve 434 1000 4 20 307047 = true := by decide +kernel

private theorem class_17_44903.subclass_20_831335 :
    boundedSieve 434 1000 4 20 831335 = true := by decide +kernel

private theorem class_17_44903.subclass_20_175975 :
    boundedSieve 434 1000 4 20 175975 = true := by decide +kernel

private theorem class_17_44903.subclass_20_700263 :
    boundedSieve 434 1000 4 20 700263 = true := by decide +kernel

private theorem class_17_44903.subclass_20_438119 :
    boundedSieve 434 1000 4 20 438119 = true := by decide +kernel

private theorem class_17_44903.subclass_20_962407 :
    boundedSieve 434 1000 4 20 962407 = true := by decide +kernel

theorem class_17_44903 :
    boundedSieve 434 1000 7 17 44903 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 44903) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 44903) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 44903) ?_ ?_
        · exact class_17_44903.subclass_20_44903
        · exact class_17_44903.subclass_20_569191
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 307047) ?_ ?_
        · exact class_17_44903.subclass_20_307047
        · exact class_17_44903.subclass_20_831335
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 175975) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 175975) ?_ ?_
        · exact class_17_44903.subclass_20_175975
        · exact class_17_44903.subclass_20_700263
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 438119) ?_ ?_
        · exact class_17_44903.subclass_20_438119
        · exact class_17_44903.subclass_20_962407

end Collatz.Certificate
