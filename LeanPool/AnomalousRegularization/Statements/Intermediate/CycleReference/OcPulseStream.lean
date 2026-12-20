/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.CycleReference.OcPulse
public import LeanPool.AnomalousRegularization.Statements.Construction.OcShear

/-! The level-`m` stream increment in the material coordinate,
`ψ = ∑_k p_k ψ_{m,k}`. -/

@[expose] public section

open Homogenization

namespace AVRegularity

/-- `ψ(t,y) = ∑_{k odd} p_k(t) ψ_{m,k}(y)`. At each `t` at most one odd pulse is active. -/
noncomputable def ocPulseStream (α q : ℝ) (Λ : ℕ) (ζ : ℝ → ℝ) (m : ℕ) (t : ℝ) (y : Vec 2) : ℝ :=
  ∑' k : {k : ℤ // Odd k}, ocPulse α q Λ ζ m k.val t * ocShear α q Λ m k.val y

end AVRegularity
