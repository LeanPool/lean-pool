/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Many.Lower
import LeanPool.FPPFluctuations.PolyLower.Main

/-!
# Corollary `many`, second assertion (growth.tex l.291), unconditional

Assembly of `le_envelope_of_condS_of_polylower` with Proposition `polylower` (`qScale_ge_of_condS`).
-/

public section

open IsotropicVariance IsotropicVariance.Paper
open FPPFluctuations.Record FPPFluctuations.Slab

namespace FPPFluctuations.Many

universe u

/-- **Corollary `many`, second assertion** (l.291): `R(s)/h → ∞` uniformly over `s ≥ h^{100}`. -/
theorem le_envelope_of_condS (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M) :
    ∀ K : ℝ, ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h → ∀ s : ℝ, h ^ (100 : ℝ) ≤ s → K * h ≤ envelope X s :=
  le_envelope_of_condS_of_polylower X (PolyLower.qScale_ge_of_condS m M X hnorm hm hX hS)

end FPPFluctuations.Many
