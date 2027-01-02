/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank: remove old class declarations; raise glacier scale

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Start
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Marker.Magnitude

/-! # Residue splitting and quadratic costs modulo n -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

/-- The scale of `expU 999`. -/
@[trop_unfold] abbrev glacierS := Scale.of (expU 999)

variable {E : EC.Env} {n : ℕˢ}

/-- The squared centered difference of two residues divided by `σ`. -/
@[internal] def saltCost (σ : ℝˢ) (x y : HZMod n) : ℝˢ :=
  (center (y-x) / σ)^2

/-- Scalar Gaussian. -/
@[internal] def salt [NeZero n] (x : Packet E ⟶ᵢ HZMod n) (σ : ℝˢ) :
    HChannel (Packet E) :=
  hot (opack fun p => opack (saltCost σ (x p)))

/-- The pointwise quotient of the representative of `x p` by `h`. -/
@[internal] def crust (x : Packet E ⟶ᵢ HZMod n) (h : ℕˢ) : Packet E ⟶ᵢ ℕˢ :=
  ★(fun p => (x p).val / h)

end OAI.NumberTheory.RankCircuits.Ramp
