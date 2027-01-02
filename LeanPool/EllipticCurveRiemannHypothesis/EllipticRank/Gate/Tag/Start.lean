/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Tag.Preserve
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Ord.Pile

/-! # Initial entries -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {a : Shape (t.g r)}

namespace Theater.Item
variable (A : t.Item)

/-- Localized starter pile at benchmark up to slack. -/
structure Starts (x : Pile t r (t.Pair r)) : Prop where
  cost : x.ht ≤ A.h + (t.N : ℝ)⁻¹ / 4
  rate : A.e ≤ x.e + (t.N : ℝ)⁻¹ / 4
  tag (i l) : Costume t.frame (t.site i.2 (t.stock.color l)) A.sku
     ((t.N : ℝ)^10 / 4) (t.s^5 / 4) x.packet.desk.2
    (t.lineLift r i l ∘ x.packet.signal)

/-- Starter supply (see ANG). -/
def Initial : Prop := ∃ (r : Shard) (x : Pile t r (t.Pair r)), A.Starts x

end Theater.Item
end OAI.NumberTheory.EllipticRank.Gate
