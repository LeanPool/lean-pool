/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Instrument

/-! # Clock -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open Arena Tally

/-- Coldness multiplier. -/
def cold (t : ℝˢ) := topS.res (hexp (-t))

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

/-- One-sided clock transfer certificate at a state and Row. -/
structure Instrument.Timed (D : Instrument E V) (r : Row) (t : ℝˢ) (Y : V.Pt) : Prop where
  heat {s} : |s| ≤ clockCap → gS.Mod (hexp (t-s)) →
    (D.dense (j E r s) Y).val =ₐ[gS.v] hexp (t-s) * (D.dense (j E r t) Y).val
  pitch {x s} : gS.Mod (hvnorm x) → |s| ≤ clockCap → gS.Mod (hexp (t-s)) →
    (D.dense (axial E r s x) Y).val =ₐ[gS.v] hexp (t-s) * (D.dense (axial E r t x) Y).val

end OAI.NumberTheory.RankCircuits.Harp
