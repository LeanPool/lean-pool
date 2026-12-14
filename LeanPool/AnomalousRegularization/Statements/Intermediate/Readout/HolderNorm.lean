/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.Readout.SupNorm
public import LeanPool.AnomalousRegularization.Statements.Intermediate.Readout.HolderSeminorm

/-! The Hölder norm `‖F‖_{C^s} = ‖F‖_∞ + [F]_{C^s}` on the torus. -/

@[expose] public section

open Homogenization
open scoped ENNReal

namespace AVRegularity

/-- `‖F‖_{C^s} = ‖F‖_∞ + sup_{x ≠ y} ‖F x - F y‖ / d(x,y)^s`, valued in `[0, ∞]`. -/
noncomputable def holderNorm {H : Type*} [NormedAddCommGroup H] (s : ℝ) (F : Vec 2 → H) :
    ℝ≥0∞ :=
  supNorm F + holderSeminorm s F

end AVRegularity
