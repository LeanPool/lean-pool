/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Clay.Horn

/-! # Legality of the horn twist -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

/-- Packet permutation: pull back via induced Ear permutation. -/
def Horn.twist (h : Horn E V) (p : HPerm (Packet E)) : V.Aut :=
  (h.action (hitEar p))⁻¹

@[legal] theorem Horn.legal_twist (h : Horn E V) : Legal h.twist := by
  unfold twist; legal

end OAI.NumberTheory.RankCircuits.Ramp
