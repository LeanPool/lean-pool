/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Eventual measure bounds under weak convergence

Portmanteau transfers lower bounds on closed events and upper bounds on open events.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace FPPFluctuations.Arr

section Portmanteau

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

theorem le_measure_of_tendsto_of_isClosed {ν : ℕ → ProbabilityMeasure Ω}
    {μ : ProbabilityMeasure Ω} (hν : Tendsto ν atTop (𝓝 μ)) {F : Set Ω} (hF : IsClosed F)
    {c : ℝ≥0∞} (h : ∀ᶠ k in atTop, c ≤ (ν k : Measure Ω) F) : c ≤ (μ : Measure Ω) F :=
  (le_limsup_of_frequently_le h.frequently).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hF)

theorem measure_eq_one_of_tendsto_of_isClosed {ν : ℕ → ProbabilityMeasure Ω}
    {μ : ProbabilityMeasure Ω} (hν : Tendsto ν atTop (𝓝 μ)) {F : Set Ω} (hF : IsClosed F)
    (h : ∀ᶠ k in atTop, (ν k : Measure Ω) F = 1) : (μ : Measure Ω) F = 1 :=
  le_antisymm prob_le_one (le_measure_of_tendsto_of_isClosed hν hF (h.mono fun _ hk => hk.ge))

theorem measure_le_of_tendsto_of_isOpen {ν : ℕ → ProbabilityMeasure Ω}
    {μ : ProbabilityMeasure Ω} (hν : Tendsto ν atTop (𝓝 μ)) {G : Set Ω} (hG : IsOpen G)
    {c : ℝ≥0∞} (h : ∀ᶠ k in atTop, (ν k : Measure Ω) G ≤ c) : (μ : Measure Ω) G ≤ c :=
  (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG).trans (liminf_le_of_frequently_le
    h.frequently)

end Portmanteau

end FPPFluctuations.Arr
