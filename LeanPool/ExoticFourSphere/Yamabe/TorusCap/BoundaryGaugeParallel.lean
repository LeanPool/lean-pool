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

/-! Parallel boundary gauges. -/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.TorusCap
open Manifolds Monopole

/-- Parallel gauge defined by `axialSymmetry t k (y 0)`. -/
@[expose]
def parallelGauge (t : TorusAngles) (k : GaugeGroup) (y : Tor3) : GaugeGroup :=
  axialSymmetry t k (y 0)

/-- Include the centralizer in the boundary gauges parallel for the specified angles. -/
@[expose]
def parallelInclusion (t : TorusAngles) : CentralizerGroup t.roots →G BoundaryGauges := by
  letI : Nonempty (CentralizerGroup t.roots →G BoundaryGauges) := ⟨1⟩
  exact Classical.epsilon fun f : CentralizerGroup t.roots →G BoundaryGauges =>
    ∀ k y, f k y = parallelGauge t k.val y

/-- Include the toral centralizer as constant boundary gauges. -/
@[expose]
def torusInclusion : CentralizerGroup ∅ →G BoundaryGauges := by
  letI : Nonempty (CentralizerGroup ∅ →G BoundaryGauges) := ⟨1⟩
  exact Classical.epsilon fun f : CentralizerGroup ∅ →G BoundaryGauges => ∀ k y, f k y = k.val

/--
Abbreviation for `{ GroupType := CentralizerGroup t.roots, traceHom := parallelInclusion t }`.
-/
abbrev parallelSubgroup (t : TorusAngles) : BoundarySubgroup traceAction :=
  { GroupType := CentralizerGroup t.roots, traceHom := parallelInclusion t }
/-- Abbreviation for `{ GroupType := CentralizerGroup ∅, traceHom := torusInclusion }`. -/
abbrev torusSubgroup : BoundarySubgroup traceAction :=
  { GroupType := CentralizerGroup ∅, traceHom := torusInclusion }

end Yamabe.TorusCap

end

end

end ExoticFourSphere
