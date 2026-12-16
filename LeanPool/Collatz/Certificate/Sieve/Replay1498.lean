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

private theorem class_17_110207.subclass_20_110207 :
    boundedSieve 434 1000 4 20 110207 = true := by decide +kernel

private theorem class_17_110207.subclass_20_634495 :
    boundedSieve 434 1000 4 20 634495 = true := by decide +kernel

private theorem class_17_110207.subclass_20_372351 :
    boundedSieve 434 1000 4 20 372351 = true := by decide +kernel

private theorem class_17_110207.subclass_20_896639 :
    boundedSieve 434 1000 4 20 896639 = true := by decide +kernel

private theorem class_17_110207.subclass_20_241279 :
    boundedSieve 434 1000 4 20 241279 = true := by decide +kernel

private theorem class_17_110207.subclass_20_765567 :
    boundedSieve 434 1000 4 20 765567 = true := by decide +kernel

private theorem class_17_110207.subclass_20_503423 :
    boundedSieve 434 1000 4 20 503423 = true := by decide +kernel

private theorem class_17_110207.subclass_20_1027711 :
    boundedSieve 434 1000 4 20 1027711 = true := by decide +kernel

theorem class_17_110207 :
    boundedSieve 434 1000 7 17 110207 = true := by
  as_aux_lemma =>
    refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
      (depth := 6) (level := 17) (residue := 110207) ?_ ?_
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 110207) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 110207) ?_ ?_
        · exact class_17_110207.subclass_20_110207
        · exact class_17_110207.subclass_20_634495
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 372351) ?_ ?_
        · exact class_17_110207.subclass_20_372351
        · exact class_17_110207.subclass_20_896639
    · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
        (depth := 5) (level := 18) (residue := 241279) ?_ ?_
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 241279) ?_ ?_
        · exact class_17_110207.subclass_20_241279
        · exact class_17_110207.subclass_20_765567
      · refine boundedSieve_of_children (blocks := 434) (fuel := 1000)
          (depth := 4) (level := 19) (residue := 503423) ?_ ?_
        · exact class_17_110207.subclass_20_503423
        · exact class_17_110207.subclass_20_1027711

end Collatz.Certificate
