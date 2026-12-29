/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Sequential

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[trop_unfold] def smallCap := Q 10000

@[internal] def smallClamp (x : ℝˢ) := max (-smallCap) (min x smallCap)

/-- A globally legal version of ρ. Used on small numbers
(far within the cutoff). -/
def readout (x : ℝˢ) := topS.res' (smallClamp x) (by unfold smallClamp; trop)

@[legal] theorem legal_readout : Legal readout := by unfold readout; legal

@[trop_trigger readout] theorem readout_eq {x} (m : |x| ≤ smallCap) :
    readout x = ρ x := by
  rw [readout,Scale.res',smallClamp,min_eq_left (by trop),max_eq_right (by trop)]

@[trop_unfold] abbrev rn (i : ℕˢ) := readout i

@[legal] theorem legal_rn : Legal rn := by unfold rn; legal

end OAI.NumberTheory.RankCircuits.Dynamo
