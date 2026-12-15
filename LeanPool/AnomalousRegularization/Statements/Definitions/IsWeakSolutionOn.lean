/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Definitions.IsWeakSolutionOnGrad

/-! Weak (energy-class) solutions of `∂ₜθ + b·∇θ − κΔθ = 0` on `[t₁, t₂] × 𝕋²` with `θ(t₁) = f`: the
weak solutions of the initial-value problems (3.2) of Theorem A and (3.4) of Theorem B. The
time-window analogue of `AVenhance.IsWeakSolutionGrad`. -/

@[expose] public section

open Homogenization

namespace AVRegularity

/-- `θ ∈ L^∞_t L²_x ∩ L²_t H¹_x` on `[t₁, t₂] × 𝕋²` with gradient `Dθ`, weakly continuous
in time on the closed window, solving the equation against every window test function, with
initial datum `f` at `t₁`. The drift term is required integrable, so no integral in the weak
form takes the Bochner junk value. -/
def IsWeakSolutionOn (b : ℝ → Vec 2 → Vec 2) (κ t₁ t₂ : ℝ) (f : Vec 2 → ℝ)
    (θ : ℝ → Vec 2 → ℝ) : Prop :=
  ∃ Dθ, IsWeakSolutionOnGrad b κ t₁ t₂ f θ Dθ

end AVRegularity
