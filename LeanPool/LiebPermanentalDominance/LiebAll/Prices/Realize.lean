/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Basic
public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Coverage
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.PricesSound
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthCover

/-! # A certificate for every restricted shape in a covered region -/

public section
namespace LiebAll.PricesData
open Lieb.AllOrders Cycles.Width

/-- Extracts the covered region from a verified payment entry. -/
@[expose] def regionOf (p : Checked) : Region :=
  ⟨p.data.q,p.data.R,p.data.area,p.data.E⟩

/-- The condition that every schedule entry is supplied by a matching verified payment. -/
@[expose] def Realized (s : Schedule) : Prop :=
  ∃ l : List (List Checked), l.map (List.map regionOf) = s

theorem cover_of_realized {s : Schedule} {n r q : ℕ} (hs : Realized s)
    (hr : 1 ≤ r) (hc : covers s n r q = true) : Cover n r q := by
  obtain ⟨l,rfl⟩ := hs
  rw [covers, List.getElem?_map] at hc
  cases he : l[q]? with
  | none => simp [he] at hc
  | some row =>
    simp only [he,Option.map_some,Option.getD_some,List.any_eq_true,List.mem_map] at hc
    obtain ⟨b,⟨p,_,rfl⟩,hb⟩ := hc
    have hb := of_decide_eq_true hb
    simp only [regionOf] at hb
    obtain ⟨rfl,hR,hA,hE⟩ := hb
    intro β γ hβ ht hl hw he
    exact prices_sound hβ ht hl hw hr hR (by omega) (by omega) p.valid

end LiebAll.PricesData
