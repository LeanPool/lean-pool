/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthReduction
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointWidth

/-! # Exclusion of a width by the shared prices -/

public section

namespace Lieb.AllOrders
open YoungDiagram LiebAll.Rank
open scoped ComplexOrder

theorem width_of_cover {n r q : ℕ} (p : Nat.Partition n)
    (hh : (ofPartition p).colLen 0 = r + 1) (hq : (ofPartition p).rowLen 0 = q)
    (hr : 11 ≤ r) (hrow : ∀ i < r + 1, r + 1 ≤ (ofPartition p).rowLen i)
    (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.PosSemidef)
    (hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant p A).re)
    (hmin : ∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
      (ofPartition p).colLen 0 ≤ (ofPartition ν).colLen 0)
    (hcover : Cover n r q) : False :=
  width_of_cover_of_paid (@width_payment) p hh hq hr hrow A ha hmax hmin hcover

end Lieb.AllOrders
