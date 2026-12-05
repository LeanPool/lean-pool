/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitGrade
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeMoment
import LeanPool.ExoticFourSphere.Yamabe.Monopole.MomentMapSharpBound
import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitWeights

/-!
# Monopole: Orbit Representatives
-/

namespace ExoticFourSphere

public section
namespace Yamabe.Monopole.CalibratedOrbit

theorem norm_v (i : CalibratedOrbit) : ‖i.v‖ = 1 :=
  Orbit.norm_v i

theorem moment_v (i : CalibratedOrbit) :
    Spinor.moment i.v = DualityComponents.mk (GaugeAlgebra.basis (.inl (1,0))) 0 0 :=
  Orbit.moment_v i

theorem grade_v (i : CalibratedOrbit) : Spinor.herm i.grade i.v = i.v :=
  Orbit.grade_v i

theorem stab_v (i : CalibratedOrbit) : Spinor.herm i.stab i.v = 0 :=
  Orbit.stab_v i

theorem reg_act_zero (T : GaugeAlgebra) (h : Spinor.act T regularOrbit.v = 0) : T = 0 :=
  Orbit.reg_act_zero T h

theorem sharp (x : Spinor)
    (hm : GaugeAlgebra.node (some 1) (Spinor.moment x 0) = Spinor.moment x 0)
    (hr : Spinor.moment x 1 = 0)
    (hi : Spinor.moment x 2 = 0) :
    ‖x‖^2 ≤ ‖Spinor.moment x 0‖ :=
  Orbit.sharp_intrinsic x hm hr hi

end Yamabe.Monopole.CalibratedOrbit

end
end ExoticFourSphere
