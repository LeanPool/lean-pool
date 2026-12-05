/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.BoundaryGaugeTraceAction
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleSpinAxialSymmetry
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CentralizerCoordinates
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-! Parallel boundary gauges. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap
open Manifolds Monopole

@[expose]
def parallelGauge (t : TorusAngles) (k : GaugeGroup) (y : Tor3) : GaugeGroup :=
  axialSymmetry t k (y 0)

@[expose]
def parallelInclusion (t : TorusAngles) : CentralizerGroup t.roots →G BoundaryGauges := by
  letI : Nonempty (CentralizerGroup t.roots →G BoundaryGauges) := ⟨1⟩
  exact Classical.epsilon fun f : CentralizerGroup t.roots →G BoundaryGauges =>
    ∀ k y, f k y = parallelGauge t k.val y

@[expose]
def torusInclusion : CentralizerGroup ∅ →G BoundaryGauges := by
  letI : Nonempty (CentralizerGroup ∅ →G BoundaryGauges) := ⟨1⟩
  exact Classical.epsilon fun f : CentralizerGroup ∅ →G BoundaryGauges => ∀ k y, f k y = k.val

abbrev parallelSubgroup (t : TorusAngles) : BoundarySubgroup traceAction :=
  { GroupType := CentralizerGroup t.roots, traceHom := parallelInclusion t }
abbrev torusSubgroup : BoundarySubgroup traceAction :=
  { GroupType := CentralizerGroup ∅, traceHom := torusInclusion }

end Yamabe.TorusCap

end

end

end OAI
