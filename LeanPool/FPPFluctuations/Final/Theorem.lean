/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Final.Little
public import LeanPool.FPPFluctuations.Slab.Defs
public import LeanPool.FPPFluctuations.Bridge.Growth
import LeanPool.FPPFluctuations.Final.Main
import LeanPool.FPPFluctuations.Final.FlatincMain
import LeanPool.FPPFluctuations.Slab.Final

/-!
# Theorem `main` (growth.tex l.60–69, l.790–812): the dichotomy, the normalized bound and the
noise-interface form

Assembly of FINAL-4 (`Final/Main.lean`) with the failure of (S), (flatinc) and Corollary `slab`.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Shift FPPFluctuations.Array
  FPPFluctuations.Bridge
open FPPFluctuations.Exp FPPFluctuations.Flat FPPFluctuations.Slab
open scoped ENNReal Topology

namespace FPPFluctuations.Final

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- `q(s) ≤ C s^{1/3}` (l.790–806): case split on (S). -/
theorem qScale_le_rpow_third (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (A : SquareArray X.toNoiseModel) :
    ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → qScale X s ≤ C * s ^ ((1 : ℝ) / 3) :=
  qScale_le_rpow_third_of_parts m M X hnorm hm hX A (envelope_le_rpow_of_not_condS m M X hnorm hm
    hX)
    (fun hS => integral_sq_flatRV_sub_le_of_condS m M X hnorm A hm hX hS) (Slab.slab m M X hnorm hm
      hX)

/-- Theorem `main` for normalized settings (μ = 1). -/
theorem lintegral_exp_rpow_le_of_normalized (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (A : SquareArray X.toNoiseModel) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((|X.TRV s ω - s| / (C * s ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2))) ∂X.P ≤ 2 :=
  lintegral_exp_rpow_le_of_normalized_of_third m M X hnorm hm hX A (qScale_le_rpow_third m M X
    hnorm hm hX A)

/-- **Theorem `main`** over the noise interface (l.62–68): exactly FINAL-4a's `GrowthOfSquareArray`
(restoring μ by `Infra.TimeConstant.rescale`). -/
theorem growthOfSquareArray : GrowthOfSquareArray :=
  growthOfSquareArray_of_third fun m M X hnorm hm hX A => qScale_le_rpow_third m M X hnorm hm hX A

end FPPFluctuations.Final
