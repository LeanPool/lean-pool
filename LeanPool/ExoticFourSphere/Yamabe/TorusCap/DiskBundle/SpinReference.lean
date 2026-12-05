/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.ConfigurationFiber
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.TorusLieCoord

/-!
# Disk Bundle: Spin Reference
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances

/-- Reference connection in global disk bundle frame. -/
def referenceConnection (t : TorusAngles) : DiskBundle → TangentFiber DiskBundle →L[ℝ]
  GaugeAlgebra :=
  let da : (ℂ × ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ _ _
  fun _ => da.smulRight ((-(2 * Real.pi)) • TorusAngles.lie t)

/-- Reference configuration defined by `Configuration.pair (referenceConnection t) 0`. -/
def referenceConfiguration (t : TorusAngles) : Configuration DiskBundle :=
  Configuration.pair (referenceConnection t) 0

theorem referenceConfiguration_A (t : TorusAngles) :
    (referenceConfiguration t).A = referenceConnection t := rfl

theorem referenceConfiguration_v (t : TorusAngles) : (referenceConfiguration t).v = 0 := rfl

theorem referenceConnection_apply (t : TorusAngles) (x : DiskBundle) (v : ℂ × ℝ × ℝ) :
    referenceConnection t x v = v.2.1 • ((-(2 * Real.pi)) • TorusAngles.lie t) := rfl

end Yamabe.TorusCap.DiskBundle

end

end

end ExoticFourSphere
