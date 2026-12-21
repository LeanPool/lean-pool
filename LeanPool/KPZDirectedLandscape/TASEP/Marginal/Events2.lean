/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Marginal.Events
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! On the countable configuration space, the BFPS edge probabilities
sum to the TASEP law of each event. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem bfps_tsum_law_singletons {N : ℕ} (t : ℝ≥0) (y : Config N)
    (E : Set (Config N)) :
    (∑' x : E, (law t y).real {x.val}) = (law t y).real E := by
  let _ := law_isProbabilityMeasure t y
  have hm := MeasureTheory.tsum_measure_preimage_singleton (μ := law t y)
    (f := id) E.to_countable (fun x _ => by
      simpa only [preimage_id] using measurableSet_singleton x)
  simp only [preimage_id] at hm
  change (∑' x : E, (law t y {x.val}).toReal) = (law t y E).toReal
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hm]

open Classical in
theorem bfps_edge_event {N : ℕ} (t : ℝ≥0) (y : Config N) (E : Set (Config N)) :
    (∑' A : ParticleArray N, if arrayInterlaces A ∧
        (∃ x ∈ E, arrayEdge A = x.val) then arrayTerminalWeight (bfpsTerminal t y) A else 0) =
      (law t y).real E := by
  rw [bfps_edge_regroup t y E, ← bfps_tsum_law_singletons t y E, tsum_subtype E (fun x => (law t
    y).real {x})]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, ite_eq_left hx]
  · rw [indicator_of_notMem hx, ite_eq_right hx]

end KPZDirectedLandscape.TASEP
