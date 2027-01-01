/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Euler

/-! # Pulse width constants -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/- Versions of fixed calibration constants in the top residue.
Triggers state relations there directly, for convenience. -/

/-- The tropical element `ρ U`. -/
def uR := ρ U

/-- The tropical element `ρ tick`. -/
def hR := ρ tick

/-- The tropical element `ρ spring`. -/
def τ := ρ spring

/-- The thin fraction `1/W^2`. -/
@[trop_unfold] def thinFraction : ℝˢ := 1/W^2

/-- The tropical element `ρ thinFraction`. -/
def zR := ρ thinFraction

/-- The small constant `1/W^500`. -/
@[trop_unfold] def delta : ℝˢ := 1/W^500

/-- The tropical element `ρ delta`. -/
def δ := ρ delta

@[trop_trigger uR] theorem uR_large : 0 < uR ∧ 1 ≺ uR := by
  unfold uR; rtrop

@[trop_trigger hR] theorem hR_ord :
    0 < hR ∧ hR ≼ 1/uR^20480 ∧ 1/uR^20480 ≼ hR := by
  unfold hR uR; xrtrop

@[trop_trigger τ] theorem τ_ord :
    0 < τ ∧ τ ≼ hR^2/uR^922 ∧ hR^2/uR^922 ≼ τ := by
  unfold hR uR τ; xrtrop

@[trop_trigger zR] theorem zR_ord :
    0 < zR ∧ zR ≼ 1/uR^2048 ∧ 1/uR^2048 ≼ zR := by
  unfold zR uR; xrtrop

@[trop_trigger δ] theorem δ_ord :
    0 < δ ∧ δ ≼ 1/uR^512000 ∧ 1/uR^512000 ≼ δ := by
  unfold δ uR; xrtrop

theorem drift_tick : drift*hR - τ ≺ τ := by
  have eq : 2*τ*rn spanN = hR := by
    have q : 2*spring*(spanN:ℝˢ) = tick := by
      unfold spring
      xtrop [span_tick]
    xrtrop [q] unfold [τ,hR]
  xtrop [drift_short]

theorem cold_taylor {s : ℝˢ} (b : |s| ≤ 1) :
    |cold s - 1 + ρ s| ≤ ρ s ^ 2 := by
  have a : |hexp (-s) - 1 + s| ≤ s ^ 2 := by
    standardize with b
    simpa using Real.abs_exp_sub_one_sub_id_le (x := -s) (by simpa)
  unfold cold; xrtrop
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
