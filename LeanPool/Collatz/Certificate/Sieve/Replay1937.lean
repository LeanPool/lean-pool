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

private theorem class_17_39707.subclass_20_39707 :
    boundedSieve 434 1000 4 20 39707 = true := by decide +kernel

private theorem class_17_39707.subclass_20_563995 :
    boundedSieve 434 1000 4 20 563995 = true := by decide +kernel

private theorem class_17_39707.subclass_20_301851 :
    boundedSieve 434 1000 4 20 301851 = true := by decide +kernel

private theorem class_17_39707.subclass_20_826139 :
    boundedSieve 434 1000 4 20 826139 = true := by decide +kernel

private theorem class_17_39707.subclass_20_170779 :
    boundedSieve 434 1000 4 20 170779 = true := by decide +kernel

private theorem class_17_39707.subclass_20_695067 :
    boundedSieve 434 1000 4 20 695067 = true := by decide +kernel

private theorem class_17_39707.subclass_20_432923 :
    boundedSieve 434 1000 4 20 432923 = true := by decide +kernel

private theorem class_17_39707.subclass_20_957211 :
    boundedSieve 434 1000 4 20 957211 = true := by decide +kernel

theorem class_17_39707 :
    boundedSieve 434 1000 7 17 39707 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 39707) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 39707) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 39707) ?_ ?_
        · exact class_17_39707.subclass_20_39707
        · exact class_17_39707.subclass_20_563995
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 301851) ?_ ?_
        · exact class_17_39707.subclass_20_301851
        · exact class_17_39707.subclass_20_826139
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 170779) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 170779) ?_ ?_
        · exact class_17_39707.subclass_20_170779
        · exact class_17_39707.subclass_20_695067
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 432923) ?_ ?_
        · exact class_17_39707.subclass_20_432923
        · exact class_17_39707.subclass_20_957211

end Collatz.Certificate
