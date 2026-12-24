/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Effective heights of the columns in a legal horizontal removal -/

public section

namespace Lieb.Tableau
open Finset Durfee

/-- The constraints used by the two-group column comparison. -/
structure ColumnData (β γ : YoungDiagram) (S : Finset (ℕ × ℕ)) (r q : ℕ)
    (e : ℕ → ℕ × ℕ) (d : ℕ → ℕ) : Prop where
  bij : Set.BijOn e ↑(range S.card) ↑S
  increasing : StrictMonoOn (fun s => (e s).2) (Set.Iio S.card)
  count : S.card ≤ q
  anti : AntitoneOn d (Set.Iio S.card)
  content : ∀ s < S.card, (d s : ℚ) = ↑(q-S.card+s+1 : ℕ) - (boxContent (e s) : ℚ)
  lower : ∀ s < S.card, 1 ≤ d s
  upper : ∀ s < S.card, d s ≤ q-S.card+r
  sum : ∑ s ∈ range S.card, d s ≤ S.card*(q-S.card)+γ.card
  sum_remove : ∑ s ∈ range S.card, d s ≤ S.card*(q-S.card+1)+(removeDiag γ S).card
  area : r*(r+1) ≤ β.card
  count_extra : S.card ≤ r+1+(β.card-r*(r+1))
  sum_extra : ∀ p, r+1 ≤ p → ∑ s ∈ Ico p S.card, d s ≤
    (S.card-p)*(q-S.card)+(β.card-r*(r+1))
  colLen : (removeDiag γ S).colLen 0 < q
  rowLen : (removeDiag γ S).rowLen 0 ≤ q

end Lieb.Tableau
