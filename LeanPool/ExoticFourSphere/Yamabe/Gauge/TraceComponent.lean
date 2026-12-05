/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.NullHomotopy
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGauge
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.BoundaryGroup
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Marking.ReferenceSmooth
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FiniteProducts

/-!
# Gauge: Trace Component
-/

namespace ExoticFourSphere


namespace Yamabe.Gauge.GaugeTrace
open Sobolev Monopole TorusCap

variable {m : ℕ} [HighOrder m]

open Manifolds TorusCap.Marking.ReferenceSolution
open scoped LieCharts

public theorem mem_component_iff_gau (g : GaugeTrace m) :
    g ∈ connectedComponent 1 ↔ HomotopicToOne (fun y => g y) := by
  apply gauge_component_iff (j := fun g : GaugeTrace m => fun y => g y)
  · exact fun _ _ h => GaugeTrace.ext (congrFun h)
  · exact continuous_apply
  · intro; rfl
  · exact dense_smooth m
  · intro F sF
    let p : ℝ → GaugeTrace m := fun t =>
      ofSmooth m (fun y => F (t,y)) (sF.comp (smooth_const.prodMk smooth_id))
    refine ⟨p, ?_, fun _ _ => rfl⟩
    exact (smooth_of_uncurry (f := p) sF).continuous

public theorem mem_component_iff (g : GaugeTrace m) :
    g ∈ connectedComponent 1 ↔ HomotopicToOne (fun y => SpinGaugeGroup.gauge (g y)) :=
  (mem_component_iff_gau g).trans (cNull_gauge_iff _).symm

end Yamabe.Gauge.GaugeTrace

end ExoticFourSphere
