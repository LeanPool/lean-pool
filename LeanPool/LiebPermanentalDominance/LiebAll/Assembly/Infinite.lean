/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Permanent
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Infinite

/-! # Permanent comparison above order 960 -/

public section

namespace Lieb.AllOrders

open Matrix YoungDiagram Lieb.Frame LiebAll.Cycles.Mesh
open scoped ComplexOrder

theorem infinite_comparison {n : ℕ} (p : Nat.Partition n)
    (hn : 961 ≤ n)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i)
    (hwide : 1000 * (ofPartition p).rowLen 0 ≤ widthFactor n * (ofPartition p).colLen 0)
    (A : Mat n) (ha : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    (normImmanant p A).re ≤ A.permanent.re := by
  obtain ⟨H,x,hH,hx,hs,henv⟩ := permanent_envelope A ha hd
  exact (immanant_le_infinite p rfl hn hrow hwide hd hH hx hs).trans (henv n le_rfl)

end Lieb.AllOrders
