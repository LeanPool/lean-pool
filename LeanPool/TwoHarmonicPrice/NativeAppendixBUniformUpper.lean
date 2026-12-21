/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeAppendixBPhysicalUpper

/-! A single error radius works for all sufficiently small mobilities and all nearby deficit
pairs. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided Cells

theorem stationary_upper_uniform {r E : ℝ} (hr : 0 < r) (hr4 : r < 4) (hE : 0 < E) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ m : ℝ,
          0 < m →
            m < δ →
              ∀ T : Plane,
                dist (normalized m T) (1, r) < δ →
                  PhysicalWitness m (m * ((lowerFrontier r).toReal + E)) T := by
  by_contra! hx
  have bad (k : ℕ) := hx (1 / ((k : ℝ) + 1)) (by positivity)
  choose m hm hu T ht hn using bad
  have hz : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hm0 : Tendsto m atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun k => (hm k).le)
      (fun k => (hu k).le)
  have hT : Tendsto (fun k => normalized (m k) (T k)) atTop (𝓝 (1, r)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun k => dist_nonneg)
        (fun k => (ht k).le)
  obtain ⟨k, hk⟩ := (stationary_upper_sequence hr hr4 hE hm hm0 T hT).exists
  exact hn k hk

end C201.AppendixB.Selector.Common
