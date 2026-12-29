/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Concert
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Result
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Port

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth ScaleSeq HX

open XTR

/-- A certificate on the unit tape, with legally visible full-tape
extensions of all cuts. -/
structure Album (z : Station) (p : Concert) where
  book : p.Book (z.V 1)
  side : Temp p.I → Lane p.I lanes → ℝˢ → z.C.Zone z.w
  legal_side : Legal side
  good (v l a) : GoodCut z.toPlates z.grid (side v l a)
  cut (v l a) : z.restrict (side v l a) 1 = (book.flag v l).cut a

attribute [legal] Album.legal_side

end OAI.NumberTheory.RankCircuits.Square
