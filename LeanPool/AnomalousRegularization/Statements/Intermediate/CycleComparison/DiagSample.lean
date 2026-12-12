/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousDiffusion.Homogenization.Ambient.Basic

/-! The diagonal sampling `b_diag(t,x) = b(t,x/ρ,x/e)` of a field of the independent variables
`(t,X,z)`, with the cell time `t = c t` (`c = ℓ^{-2}`). For continuous `b` the sampling is the
composition. No `L²` extension of the sampling is needed: all sampled fields in the statements are
`C^∞`. -/

@[expose] public noncomputable section

open Homogenization

namespace AVRegularity

/-- `b_diag(t,x) = b(c t, ρ⁻¹ x, e⁻¹ x)`. -/
def diagSample {E : Type*} (c ρ e : ℝ) (b : ℝ → Vec 2 → Vec 2 → E) (t : ℝ) (x : Vec 2) : E :=
  b (c * t) (ρ⁻¹ • x) (e⁻¹ • x)

end AVRegularity
