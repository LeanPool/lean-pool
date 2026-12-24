/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# Durfee rank of a partition

Public definition file used by the headline theorem statements in `Lieb/Frozen/`.

The Durfee rank `δ(p)` of a partition `p : Nat.Partition n` is the side length of the largest
square contained in its Young diagram, equivalently the number of main-diagonal cells `(i, i)`
belonging to `YoungDiagram.ofPartition p`.
-/

@[expose] public section

namespace Lieb

/-- The Durfee rank `δ(p)` of a partition `p : Nat.Partition n`: the number of main-diagonal cells
`(i, i)` in `YoungDiagram.ofPartition p` (equivalently, the side length of its Durfee square). -/
def partitionDurfeeRank {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((YoungDiagram.ofPartition p).cells.filter fun c => c.1 = c.2).card

end Lieb
