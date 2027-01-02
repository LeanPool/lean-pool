/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Port

/-! # Size bound for radial views -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth
theorem rad_sized (z : Station) {s} (hs : z.Live s) : (z.rad s).Sized s :=
  ⟨z.rad_on hs,zero_le_one,by rtrop,fun c => by rw [z.rad_rank hs c,one_mul]⟩

end OAI.NumberTheory.RankCircuits.Square.Station
