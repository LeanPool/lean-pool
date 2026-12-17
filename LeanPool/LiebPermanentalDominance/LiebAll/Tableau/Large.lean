/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck21

/-! # Short-support estimates for orders 529 through 960 -/

public section

namespace Lieb.Tableau
namespace Machine

open YoungDiagram LiebAll.Cycles.Bands

theorem estimates_large {n : ℕ} {p : Nat.Partition n} (hd : (dataLarge (selectLarge n)).Spec p)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    Estimates p (largeFor n).cell (largeFor n).target := by
  apply hd.generalEstimates _ hrow
  unfold selectLarge largeFor
  split_ifs
  · exact test101
  · exact test102
  · exact test103
  · exact test104
  · exact test105

end Machine

end Lieb.Tableau
