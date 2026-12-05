/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitMetric
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorLift

/-!
# Monopole: Orbit Lift
-/

namespace ExoticFourSphere

public section
namespace Yamabe.Monopole
open Metric

namespace CalibratedOrbit

theorem mem_orbit (i : CalibratedOrbit) {x : Spinor} :
    x ∈ i.orbit ↔ ∃ g : CoveringGaugeGroup, Spinor.gaugeLift g i.v = x := by
  simp only [Spinor.gaugeLift_eq]
  rfl

theorem phase_v (i : CalibratedOrbit) (z : Circle) :
    Spinor.gaugeLift (i.phaseLift z) i.v = (z:ℂ) • i.v := by
  rw [Spinor.gaugeLift_eq, phase_v0]

theorem j_v (i : CalibratedOrbit) :
    Spinor.gaugeLift i.jLift i.v = Spinor.j i.rev.v := by
  rw [Spinor.gaugeLift_eq, j_v0]

theorem gaugeLift_mem (i : CalibratedOrbit) (g : CoveringGaugeGroup) {x : Spinor} (h
  : x ∈ i.orbit) :
    Spinor.gaugeLift g x ∈ i.orbit := by
  rw [Spinor.gaugeLift_eq]; exact i.gaugeLift0_mem _ h

theorem infDist_gaugeLift (i : CalibratedOrbit) (g : CoveringGaugeGroup) (x : Spinor) :
    infDist (Spinor.gaugeLift g x) i.orbit = infDist x i.orbit := by
  rw [Spinor.gaugeLift_eq, infDist_gaugeLift0]

end CalibratedOrbit
namespace Spinor

theorem distRegularOrbit_gaugeLift (g : CoveringGaugeGroup) (x : Spinor) :
    distRegularOrbit (gaugeLift g x) = x.distRegularOrbit := by rw [gaugeLift_eq,
      distRegularOrbit_gaugeLift0]

theorem distCalibratedOrbits_gaugeLift (g : CoveringGaugeGroup) (x : Spinor) :
    distCalibratedOrbits (gaugeLift g x) = x.distCalibratedOrbits := by rw [gaugeLift_eq,
      distCalibratedOrbits_gaugeLift0]

end Spinor
end Yamabe.Monopole
end

end ExoticFourSphere
