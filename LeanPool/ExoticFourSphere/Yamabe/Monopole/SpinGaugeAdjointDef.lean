/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGauge
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Lie.Adjoint
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeGroupLie

/-!
# Monopole: Spin Gauge Adjoint Def
-/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped InnerProductSpace

/-- The ad gauge is `(Lie.Ad AdjointGaugeGroup).comp adj`. -/
abbrev adGauge : SpinGaugeGroup →G (GaugeAlgebra ≃L[ℝ] GaugeAlgebra) :=
    (Lie.Ad AdjointGaugeGroup).comp adj

theorem adGauge_apply (x : SpinGaugeGroup) : adGauge x = (Lie.Ad AdjointGaugeGroup) (adj x) := rfl

end Yamabe.Monopole.SpinGaugeGroup

end

end

end ExoticFourSphere
