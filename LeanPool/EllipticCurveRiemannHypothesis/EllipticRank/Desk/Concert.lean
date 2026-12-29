/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Output

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX

abbrev precision := QS 502900000

/-- Input bit set and recoding menu. -/
structure Concert where
  I : NSA.Obj.{0}
  [finite : HFinite I]
  size : precision.Mod (hcard I)
  menu : Menu I
  bound : precision.Mod (hlog (HFinset.card menu + 1))

attribute [instance] Concert.finite

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}

/-- The desired flagged certificate (part of an album). -/
abbrev Concert.Book (p : Concert) (V : C.Obj) :=
  Cert V precision certRadius lanes p.menu

end OAI.NumberTheory.RankCircuits.XTR
