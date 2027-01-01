/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.LensProjection
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.STA.Paint

/-! # Lens objects at a hit side -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth

namespace HitSide

/-- Lipschitz depth of a hit. -/
@[trop_unfold] abbrev depth (n : HitSide) (L H : Slot) (p : HPrime) : ℝˢ :=
  hitDepth (n.low L H p) (n.high L H p) p

@[legal] theorem legal_depth (n : HitSide) : Legal n.depth := by unfold depth; legal

end HitSide

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station)

/-- Common target of the two projections at the hit. -/
abbrev lensObj (n : HitSide) (L H : Slot) (p : HPrime) :=
  z.Lens (n.low L H p) (n.high L H p) p

/-- The map from the canonical `Y L p` into the lens object, given by `loOn` on the low and high
bounds. -/
abbrev lensLow (n : HitSide) (L H : Slot) (p : HPrime) :
    z.Y L p .canon ⟶ₕ z.lensObj n L H p :=
  z.loOn (n.low L H p) (n.high L H p) L p

/-- The map from the canonical `Y H p` into the lens object, given by `hiOn` on the low and high
bounds. -/
abbrev lensHigh (n : HitSide) (L H : Slot) (p : HPrime) :
    z.Y H p .canon ⟶ₕ z.lensObj n L H p :=
  z.hiOn (n.low L H p) (n.high L H p) H p

@[legal] theorem legal_lensObj (n : HitSide) : Legal (z.lensObj n) := by unfold lensObj; legal
@[legal] theorem legal_lensLow (n : HitSide) : Legal (z.lensLow n) := by unfold lensLow; legal
@[legal] theorem legal_lensHigh (n : HitSide) : Legal (z.lensHigh n) := by unfold lensHigh; legal

/-- Projection of low reduction. -/
abbrev lensLowAt (n : HitSide) (L H : Slot) (p : HPrime)
    (U : (z.X L).Sub) : (z.lensObj n L H p).Sub :=
  (z.lensLow n L H p).image (z.paint L p .canon U)

/-- Projection of high reduction. -/
abbrev lensHighAt (n : HitSide) (L H : Slot) (p : HPrime)
    (U : (z.X H).Sub) : (z.lensObj n L H p).Sub :=
  (z.lensHigh n L H p).image (z.paint H p .canon U)

@[legal] theorem legal_lensLowAt (n : HitSide) : Legal (z.lensLowAt n) := by
  unfold lensLowAt; legal

@[legal] theorem legal_lensHighAt (n : HitSide) : Legal (z.lensHighAt n) := by
  unfold lensHighAt; legal

namespace LensCross
variable {z} {n : HitSide} {L H : Slot} {S : HFinset hPrimes} {p : HPrime}
variable (lc : z.LensCross n L H S)
include lc

theorem lowProjection (hp : p ∈ S) :
    z.LowProjection (n.low L H p) (n.high L H p) p 1
      (z.radY L p .canon) (z.lensLow n L H p) :=
  z.lowProjection (lc.pairing hp) lc.low (n.low_sub ..)

theorem highProjection (hp : p ∈ S) :
    z.HighProjection (n.low L H p) (n.high L H p) p 1
      (z.radY H p .canon) (z.powY H p .canon) (z.lensHigh n L H p) :=
  z.highProjection (lc.pairing hp) lc.high (n.high_sub ..)

theorem low_surj (hp : p ∈ S) : (z.lensLow n L H p).Surjective :=
  z.loOn_surj (lc.pairing hp) lc.low (n.low_sub ..).le

theorem high_surj (hp : p ∈ S) : (z.lensHigh n L H p).Surjective :=
  z.hiOn_surj (lc.pairing hp) lc.high (n.high_sub ..).le

theorem lens_ey (hp : p ∈ S) {x} (hx : z.Width x) :
    (z.lensLow n L H p).comp (z.ey L p x) =
      (z.lensHigh n L H p).comp (z.ey H p x) :=
  z.lensOn_ey (lc.pairing hp) lc.low (n.low_sub ..).le lc.high (n.high_sub ..).le hx

theorem dim_lensObj (hp : p ∈ S) : (z.lensObj n L H p).dim = z.G.res (n.dim L H p) :=
  z.dim_Lens (lc.pairing hp)

end LensCross
end Station
end OAI.NumberTheory.RankCircuits.Square
