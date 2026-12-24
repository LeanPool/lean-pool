/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthCertificate

/-! # Price coverage for a fixed order, height and width -/

public section

namespace Lieb.AllOrders

/-- The width tests supply a certificate for every restriction of the tail. -/
@[expose] def Cover (n r q : ℕ) : Prop :=
  ∀ (β γ : YoungDiagram), β.colLen 0 = r → r+1 ≤ β.rowLen (r-1) →
    γ ≤ β → β.rowLen 0 ≤ q → β.card = n-q → LiebAll.Rank.WidthCertificate γ q r

end Lieb.AllOrders
