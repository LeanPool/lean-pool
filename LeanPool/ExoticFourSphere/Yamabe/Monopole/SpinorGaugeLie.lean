/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorGauge
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorLiftLie
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeGroupLie

/-! # Derivative of the effective gauge action -/

namespace ExoticFourSphere

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Manifolds

theorem dLie_gauge : gauge.dLie = act := by
  have h : gauge.comp GaugeGroup.proj = gaugeLift := SmoothGroupHom.ext gauge_proj
  have e := gauge.dLie_comp GaugeGroup.proj
  rw [h, dLie_gaugeLift, GaugeGroup.dLie_proj] at e
  exact e.symm

theorem gauge_exp (x : GaugeAlgebra) :
    (gauge (Lie.exp GaugeGroup x)).toContinuousLinearMap = NormedSpace.exp (act x) := by
  rw [gauge.map_exp, dLie_gauge, Lie.exp_gl]

theorem act_injective : Function.Injective act := by
  rw [← dLie_gauge]
  exact gauge.injective_dLie gauge_injective

end Yamabe.Monopole.Spinor

end

end ExoticFourSphere
