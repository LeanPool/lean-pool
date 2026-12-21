/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Permanent
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Finite

/-! # The peeled comparison for orders 144 through 528 -/

public section

namespace Lieb.AllOrders
open YoungDiagram Lieb.Frame
open scoped ComplexOrder

theorem small_comparison {n : ℕ} (p : Nat.Partition n)
    (hl : 144 ≤ n) (hu : n ≤ 528) (hh : 12 ≤ (ofPartition p).colLen 0)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ LiebAll.Rank.widthBound n ((ofPartition p).colLen 0))
    (A : Mat n) (ha : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    (normImmanant p A).re ≤ A.permanent.re :=
  finite_comparison loss_free p rfl hl hu hh hrow hwide
    (fun hn he => Tableau.Machine.estimates_small hn he hrow)
    (fun hn he => Tableau.Machine.estimates_mid hn he hrow) A ha hd

end Lieb.AllOrders
